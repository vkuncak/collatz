import unittest
from dataclasses import replace
from fractions import Fraction

from collatz_ordinal.adaptive_dependencies.program import check_program, expand, materialize
from collatz_ordinal.arithmetic.certificates import affine_word, check_certificate, shortcut
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.terminal_ladders.parser import select_certificate as previous_select
from collatz_ordinal.transport.transport import SEED_TAIL, check_transport
from .parser import recognize, select_certificate
from .program import (
    Burst, Family, check_family, contains, delayed_terminal_family,
    first_failure_condition, make_family, replay_family,
)


class TwoBurstTests(unittest.TestCase):
    def test_compressed_programs_match_independent_parity_and_affine_checks(self):
        families = (
            make_family((Burst((2,), 1),)),
            make_family((Burst((3,), 4),)),
            make_family((Burst((2,), 1), Burst((2,), 2))),
            delayed_terminal_family((2, 2), 3, 4),
            make_family((Burst((2, 2, 2, 3), 1), Burst((2,), 6))),
        )
        for family in families:
            self.assertTrue(check_family(family))
            self.assertTrue(check_program(family.program).accepted)
            flat = materialize(family.program)
            self.assertTrue(check_certificate(flat).accepted)
            word = ''.join(''.join('1' * a + '0' for a in burst.phase_lengths)
                           + '10' * burst.tail_pairs for burst in family.bursts)
            self.assertEqual(flat.word, word)
            direct = affine_word(word)
            self.assertEqual((direct.steps, direct.odd_steps, direct.offset, direct.residue),
                             (family.program.steps, family.program.odd_steps,
                              family.program.offset, family.program.residue))
            for lift in (0, 1, 3):
                n = flat.least + lift * (1 << flat.depth)
                current = n
                for bit in word:
                    self.assertGreater(current, 1)
                    self.assertEqual(current % 2, int(bit))
                    current = shortcut(current)
                replay = replay_family(family, n)
                self.assertEqual(current, replay['endpoint'])
                self.assertLess(current, n)
                for burst in replay['bursts'][:-1]:
                    self.assertTrue(burst['maximal_tail'])
                    self.assertEqual(burst['endpoint'] % 4, 3)

    def test_first_failure_is_separate_from_full_class_soundness(self):
        family = make_family((Burst((2,), 1), Burst((2,), 2)))
        self.assertEqual(first_failure_condition(family),
                         {'kind': 'upper_bound_on_original_input', 'maximum_original_input': 4})
        n = family.program.least
        replay = replay_family(family, n)
        self.assertFalse(replay['genuine_two_burst_trace'])
        self.assertEqual(replay['earliest_tail_below_original'], 1)
        parsed = recognize(n)
        self.assertTrue(parsed.accepted)
        self.assertEqual(len(parsed.bursts), 1)
        self.assertLess(parsed.endpoint, n)
        delayed = delayed_terminal_family((2, 2), 3, 4)
        self.assertEqual(first_failure_condition(delayed)['kind'], 'automatic_for_every_positive_input')
        self.assertTrue(replay_family(delayed)['genuine_two_burst_trace'])

    def test_maximal_final_tail_and_successful_word_bounds(self):
        family = make_family((Burst((2, 2, 2, 3), 1), Burst((2,), 6)))
        parsed = recognize(family.program.least)
        self.assertTrue(parsed.accepted)
        self.assertEqual(parsed.bursts[0], family.bursts[0])
        self.assertEqual(parsed.bursts[-1].tail_pairs, 7)
        self.assertGreater(parsed.consumed_bits, family.program.steps)
        self.assertLess(parsed.consumed_bits, 14 * parsed.start.bit_length())
        for n in (11, 303, 305147, 9709639, family.program.least):
            result = recognize(n)
            self.assertTrue(result.accepted)
            bound = (6 if len(result.bursts) == 1 else 14) * n.bit_length()
            self.assertLess(result.consumed_bits, bound)
            self.assertEqual(result.family.program.steps, result.consumed_bits)
            self.assertTrue(all(0 <= after < before for before, after in result.dependency_trace))
            if len(result.bursts) == 2:
                self.assertGreaterEqual(result.tail_records[0]['endpoint'], n)
                self.assertTrue(result.tail_records[0]['endpoint_is_odd'])

    def test_uniform_whole_class_new_coverage_and_exact_special_tier(self):
        family = delayed_terminal_family((2, 2), 3, 4)
        self.assertEqual((family.program.depth, family.program.residue, family.program.least),
                         (24, 9709639, 9709639))
        self.assertEqual(Fraction(1, 1 << family.program.depth), Fraction(1, 16777216))
        for lift in (0, 1, 2, 7):
            n = family.program.least + lift * (1 << family.program.depth)
            self.assertEqual(previous_select(n).status, 'coverage_gap')
            self.assertEqual(resolve(n, 3).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, 4).selection.status, 'certified')
            new = select_certificate(n)
            self.assertEqual(new.status, 'certified')
            self.assertTrue(check_transport(new.transport).accepted)
            self.assertEqual(len(recognize(n).bursts), 2)
        for phases, h, q in (((), 3, 5), ((2,), 3, 5), ((2, 3), 3, 8)):
            sample = delayed_terminal_family(phases, h, q)
            n = sample.program.least
            self.assertEqual(resolve(n, len(phases) + 1).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, len(phases) + 2).selection.status, 'certified')

    def test_uniform_v_families_and_pumped_seed_edge(self):
        for t, h in ((0, 3), (1, 3), (2, 5), (3, 3), (3, 8)):
            family = make_family((Burst((2,) * t + (h,), 1), Burst((2,), 2 * h)))
            for lift in (0, 1):
                n = family.program.least + lift * (1 << family.program.depth)
                parsed = recognize(n)
                self.assertTrue(parsed.accepted)
                self.assertEqual(len(parsed.bursts), 2)
                self.assertEqual(resolve(n, t).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, t + 1).selection.status, 'certified')
        terminal_five = '1' * 5 + '0' + '10' + '110' + '10' * 10
        self.assertEqual(terminal_five[:12], SEED_TAIL[:12])
        self.assertNotEqual(terminal_five[:13], SEED_TAIL[:13])
        # For h>=8, h pairs of the second tail still leave the original target open.
        for h in (8, 10, 20):
            family = make_family((Burst((h,), 1), Burst((2,), 2 * h)))
            replay = replay_family(family)
            entry = replay['bursts'][1]['tail_entry']
            after_h = 1 + 3 ** h * ((entry - 1) >> (2 * h))
            self.assertGreater(after_h, family.program.least)

    def test_explicit_reset_obstruction_and_other_raw_gaps(self):
        for j in (2, 4, 6, 10, 30):
            n = ((1 << (6 * j + 2)) - 13) // 9
            parsed = recognize(n)
            self.assertFalse(parsed.accepted)
            self.assertEqual(len(parsed.bursts), 1)
            self.assertEqual(parsed.bursts[0].tail_pairs, 1)
            self.assertGreater(parsed.tail_records[0]['endpoint'], n)
            self.assertFalse(parsed.tail_records[0]['endpoint_is_odd'])
            self.assertIn('ends even', parsed.reason)
        failed = recognize(703)
        self.assertFalse(failed.accepted)
        self.assertEqual([record['endpoint'] for record in failed.tail_records], [3007, 14455])
        self.assertIn('two maximal bursts', failed.reason)
        self.assertIn('consecutive even', recognize(927).reason)

    def test_previous_public_successes_and_bounded_nonmember_parsing(self):
        for n in (1, 159, 327, 1819, 116507, 303, 305147, 23379963):
            old, new = previous_select(n), select_certificate(n)
            self.assertIn(old.status, ('certified', 'terminal'))
            self.assertEqual(new.status, old.status)
        for n in range(2, 1001):
            parsed = recognize(n)
            self.assertLessEqual(parsed.consumed_bits, parsed.bit_budget)
            self.assertLessEqual(parsed.phase_reads, parsed.bit_budget // 3 + 1)
            self.assertTrue(all(0 <= after < before for before, after in parsed.dependency_trace))
        for n in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                recognize(n)

    def test_invalid_programs_and_tampered_original_target_data(self):
        for phases, q in (((), 1), ((1,), 1), ((2,), 0), ((True,), 1), ((2,), True)):
            with self.assertRaises(ValueError):
                Burst(phases, q)
        with self.assertRaises(ValueError):
            make_family((Burst((2,), 1),) * 3)
        with self.assertRaises(ValueError):
            make_family((Burst((20,), 1),))
        family = delayed_terminal_family((2, 2), 3, 4)
        for changed in (
            replace(family, program=replace(family.program, offset=family.program.offset + 1)),
            replace(family, program=replace(family.program, residue=family.program.residue ^ 1)),
            replace(family, program=replace(family.program, lower_bound=family.program.lower_bound + 1)),
            Family((42,), family.program),
        ):
            self.assertFalse(check_family(changed))
        with self.assertRaises(ValueError):
            replay_family(family, family.program.least + 1)


if __name__ == '__main__':
    unittest.main()
