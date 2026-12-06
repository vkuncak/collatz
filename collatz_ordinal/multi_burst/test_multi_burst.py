"""Semantic and boundary checks for the finite-burst extension."""
from dataclasses import replace
from fractions import Fraction
import unittest

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.arithmetic.certificates import affine_word, check_certificate, shortcut
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.two_burst.parser import recognize as previous_recognize
from collatz_ordinal.two_burst.parser import select_certificate as previous_select
from collatz_ordinal.transport.transport import SEED_TAIL, check_transport
from .parser import (
    adaptive_burst_cap, budget_fraction, recognize, recognize_adaptive,
    select_adaptive, select_certificate,
)
from .program import (
    Burst, Family, check_family, contains, delayed_terminal_family, expanding_delay_family,
    first_failure_conditions, make_family, replay_family,
)


class MultiBurstTests(unittest.TestCase):
    def test_shared_programs_match_flat_guards_and_actual_parity(self):
        families = (
            make_family((Burst((2,), 1),)),
            make_family((Burst((2,), 1), Burst((2,), 2))),
            delayed_terminal_family(2, (2,), 3, 4),
            delayed_terminal_family(3, (), 6, 12),
            delayed_terminal_family(9, (), 18, 36),
        )
        for family in families:
            self.assertTrue(check_family(family))
            certificate = materialize(family.program)
            self.assertTrue(check_certificate(certificate).accepted)
            direct = affine_word(certificate.word)
            self.assertEqual((direct.steps, direct.odd_steps, direct.offset, direct.residue),
                             (certificate.steps, certificate.odd_steps,
                              certificate.offset, certificate.residue))
            for lift in (0, 1, 3):
                n = certificate.least + lift * (1 << certificate.depth)
                current = n
                for bit in certificate.word:
                    self.assertGreater(current, 1)
                    self.assertEqual(current % 2, int(bit))
                    current = shortcut(current)
                self.assertEqual(current, replay_family(family, n)['endpoint'])
                self.assertLess(current, n)
        self.assertLessEqual(len(families[-1].program.nodes), 9)
        self.assertGreater(families[-1].program.steps, 100)

    def test_exact_rational_budgets_and_natural_dependency_edges(self):
        n = 17
        self.assertEqual(Fraction(*budget_fraction(n, 1)), 6 * n.bit_length())
        self.assertEqual(Fraction(*budget_fraction(n, 2)), 14 * n.bit_length())
        self.assertEqual(Fraction(*budget_fraction(n, 3)), Fraction(74, 3) * n.bit_length())
        for n in (11, 303, 703, 927, 9709639, 46435143, 878598139):
            for bursts in (1, 2, 3, 5):
                result = recognize(n, bursts)
                self.assertEqual(result.bit_budget,
                                 result.budget_numerator // result.budget_denominator)
                self.assertLessEqual(result.consumed_bits, result.bit_budget)
                self.assertLessEqual(result.phase_reads, result.bit_budget // 3 + 1)
                self.assertTrue(all(0 <= after < before for before, after in result.dependency_trace))
                if result.accepted:
                    numerator, denominator = budget_fraction(n, result.minimum_bursts)
                    self.assertLess(result.consumed_bits * denominator, numerator)
        for n in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                recognize(n, 3)
        for count in (0, -1, True, 2.5):
            with self.assertRaises(ValueError):
                recognize(1, count)

    def test_R_two_conservativity_and_raw_monotonicity(self):
        for n in tuple(range(2, 2001)) + (9709639, 878598139, 46435143):
            previous, current = previous_recognize(n), recognize(n, 2)
            self.assertEqual(previous.accepted, current.accepted)
            if previous.accepted:
                self.assertEqual(previous.endpoint, current.endpoint)
                self.assertEqual(previous.bursts, current.bursts)
                self.assertEqual(materialize(previous.family.program), materialize(current.family.program))
            states = [recognize(n, count) for count in (1, 2, 3)]
            for left, right in zip(states, states[1:]):
                if left.accepted:
                    self.assertTrue(right.accepted)
                    self.assertEqual(left.bursts, right.bursts)
                    self.assertEqual(left.endpoint, right.endpoint)
        # Generic full classes can already descend after an earlier tail.
        family = make_family((Burst((2,), 1), Burst((2,), 2)))
        self.assertEqual(replay_family(family)['earliest_tail_below_original'], 1)
        self.assertEqual(recognize(family.program.least, 2).minimum_bursts, 1)
        self.assertEqual(first_failure_conditions(family)[0]['maximum_original_input'], 4)

    def test_strict_new_entire_cylinder_and_exact_named_tier(self):
        family = delayed_terminal_family(2, (2,), 3, 4)
        self.assertEqual((family.program.depth, family.program.residue,
                          family.program.lower_bound, family.program.least),
                         (27, 46435143, 78, 46435143))
        self.assertEqual(replay_family(family)['endpoint'], 44678467)
        for lift in (0, 1, 2, 7):
            n = family.program.least + lift * (1 << family.program.depth)
            self.assertEqual(previous_select(n).status, 'coverage_gap')
            self.assertEqual(resolve(n, 3).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, 4).selection.status, 'certified')
            for count in (1, 2):
                self.assertFalse(recognize(n, count).accepted)
            result = recognize(n, 3)
            self.assertTrue(result.accepted)
            self.assertEqual(result.minimum_bursts, 3)
            self.assertTrue(all(row['endpoint'] > n for row in result.tail_records[:-1]))
            selected = select_certificate(n)
            self.assertEqual(selected.status, 'certified')
            self.assertTrue(check_transport(selected.transport).accepted)
        self.assertTrue(all(row['kind'] == 'automatic_for_every_positive_input'
                            for row in first_failure_conditions(family)))
        for delays, phases, h, q in ((0, (2, 2, 2), 3, 8), (1, (), 3, 6),
                                     (2, (2,), 5, 10), (3, (), 6, 12)):
            sample = delayed_terminal_family(delays, phases, h, q)
            n, tier = sample.program.least, delays + len(phases) + 1
            self.assertEqual(recognize(n, delays + 1).minimum_bursts, delays + 1)
            self.assertEqual(resolve(n, tier - 1).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, tier).selection.status, 'certified')

    def test_persistent_raw_obstruction_and_preserved_public_coverage(self):
        for j in (2, 4, 6, 10, 30):
            n = ((1 << (6 * j + 2)) - 13) // 9
            for count in (1, 2, 3, 10, 100):
                result = recognize(n, count)
                self.assertFalse(result.accepted)
                self.assertIsNone(result.minimum_bursts)
                self.assertEqual(len(result.bursts), 1)
                self.assertGreater(result.tail_records[0]['endpoint'], n)
                self.assertFalse(result.tail_records[0]['endpoint_is_odd'])
        for n in (1, 159, 327, 1819, 116507, 303, 305147, 23379963, 9709639, 878598139):
            previous, current = previous_select(n), select_certificate(n)
            self.assertIn(previous.status, ('certified', 'terminal'))
            self.assertEqual(previous.status, current.status)

    def test_rejects_changed_original_cutoff_and_malformed_structure(self):
        for bursts in ((), (42,)):
            with self.assertRaises(ValueError):
                make_family(bursts)
        with self.assertRaises(ValueError):
            make_family((Burst((3,), 1),) * 10)
        for delays, phases, h, q in ((True, (), 3, 4), (-1, (), 3, 4),
                                     (1, (1,), 3, 4), (1, (), 2, 4), (1, (), 3, 0)):
            with self.assertRaises(ValueError):
                delayed_terminal_family(delays, phases, h, q)
        family = delayed_terminal_family(2, (2,), 3, 4)
        for altered in (
            replace(family, program=replace(family.program, lower_bound=2)),
            replace(family, program=replace(family.program, offset=family.program.offset + 1)),
            replace(family, program=replace(family.program, residue=family.program.residue ^ 1)),
            Family((42,), family.program),
        ):
            self.assertFalse(check_family(altered))
        self.assertFalse(contains(family, family.program.least + 1))
        with self.assertRaises(ValueError):
            replay_family(family, family.program.least + 1)

    def test_input_derived_adaptive_cap_accepts_unbounded_uniform_burst_family(self):
        # W_(t,R,h)=P2^t Q^(R-1) P_h T_(2h), h>=max(3,t+2(R-1)).
        for t, count in ((0, 1), (1, 3), (0, 4), (2, 5), (1, 10), (0, 20)):
            h = max(3, t + 2 * (count - 1))
            if count == 1:
                bursts = (Burst((2,) * t + (h,), 2 * h),)
            else:
                bursts = ((Burst((2,) * t + (3,), 1),)
                          + (Burst((3,), 1),) * (count - 2)
                          + (Burst((h,), 2 * h),))
            family = make_family(bursts)
            n = family.program.least
            self.assertGreater(n, 3 ** (2 * h))
            self.assertGreaterEqual(adaptive_burst_cap(n), count)
            parsed = recognize_adaptive(n)
            self.assertTrue(parsed.accepted)
            self.assertEqual(parsed.minimum_bursts, count)
            self.assertEqual(parsed.max_bursts, max(3, n.bit_length()))
            self.assertEqual(select_adaptive(n).status, 'certified')
            if count > 1:
                self.assertFalse(recognize(n, count - 1).accepted)
        for n in (1819, 9709639, 46435143):
            self.assertEqual(select_adaptive(n).status, 'certified')
        self.assertFalse(recognize_adaptive(1819).accepted)
        for n in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                adaptive_burst_cap(n)

    def test_named_general_phase_lists_have_exact_tier_and_input_bounds(self):
        for phase_lists, pairs in (
            (((3,),), 4),
            (((3,), (2, 3), (2, 2, 3)), 6),
            (((2, 5), (3, 4), (2, 2, 3)), 12),
            (((4,), (2, 3), (3,), (3, 4)), 15),
        ):
            family = expanding_delay_family(phase_lists, pairs)
            count, tier = len(phase_lists), sum(map(len, phase_lists))
            for lift in (0, 1):
                n = family.program.least + lift * (1 << family.program.depth)
                self.assertGreater(n, 1 << (count + 1))
                self.assertLessEqual(tier + count, 2 * n.bit_length() - 3)
                self.assertTrue(replay_family(family, n)['all_proper_tails_fail_original'])
                parsed = recognize_adaptive(n)
                self.assertEqual(parsed.minimum_bursts, count)
                self.assertEqual(resolve(n, tier - 1).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, tier).selection.status, 'certified')
                self.assertTrue(all(row['kind'] == 'automatic_for_every_positive_input'
                                    for row in first_failure_conditions(family)))
        self.assertTrue(SEED_TAIL.endswith('00'))
        self.assertTrue(SEED_TAIL.startswith('11111'))
        self.assertNotIn('10101010', SEED_TAIL)
        for lists, pairs in (((), 4), (((2,),), 4), (((2, 3), (4, 2)), 4), (((3,),), 3)):
            with self.assertRaises(ValueError):
                expanding_delay_family(lists, pairs)


if __name__ == '__main__':
    unittest.main()
