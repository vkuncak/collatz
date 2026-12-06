"""Independent guard, retained-target, program, and coverage checks."""
from dataclasses import replace
import unittest

from collatz_ordinal.adaptive_dependencies.program import Node
from collatz_ordinal.arithmetic.certificates import affine_word, check_certificate, make_certificate, shortcut
from collatz_ordinal.multi_burst.parser import select_adaptive as previous_select
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.two_burst.parser import recognize as previous_raw
from collatz_ordinal.transport.transport import check_transport
from .parser import recognize, select_certificate
from .program import (
    Burst, Family, bridge_family, check_family, check_program, contains, expand,
    make_family, make_program_certificate, materialize, replay_family, summaries,
)


class EvenConnectorTests(unittest.TestCase):
    def test_extended_programs_match_flat_affine_and_actual_guards(self):
        families = (
            make_family((Burst((2,), 1),)),
            make_family((Burst((3,), 1),), 1),
            make_family((Burst((3,), 1),), 2),
            make_family((Burst((2,), 1), Burst((3,), 4)), 1),
            bridge_family((), (2, 2), 3, 4),
            bridge_family((2, 3), (2,), 5, 12),
        )
        for family in families:
            self.assertTrue(check_family(family))
            self.assertTrue(check_program(family.program).accepted)
            certificate = materialize(family.program)
            self.assertTrue(check_certificate(certificate).accepted)
            value = affine_word(certificate.word)
            self.assertEqual((value.steps, value.odd_steps, value.offset),
                             (certificate.steps, certificate.odd_steps, certificate.offset))
            self.assertEqual(certificate.residue % (1 << value.steps), value.residue)
            for lift in (0, 1, 3):
                n = certificate.least + lift * (1 << certificate.depth)
                current = n
                for bit in certificate.word:
                    self.assertGreater(current, 1)
                    self.assertEqual(current % 2, int(bit))
                    current = shortcut(current)
                replay = replay_family(family, n)
                self.assertEqual(current, replay['endpoint'])
                self.assertLess(current, n)
                if family.connector_length:
                    self.assertTrue(replay['connector']['endpoint_is_odd'])
        nodes = (Node('even', 1), Node('repeat', 3, (0,)))
        program = make_program_certificate(nodes, 1, 2, 1)
        self.assertEqual((summaries(nodes)[1].steps, summaries(nodes)[1].offset), (3, 0))
        self.assertEqual(expand(nodes, 1), '000')
        self.assertTrue(check_certificate(materialize(program)).accepted)

    def test_terminal_connector_requires_the_extra_endpoint_bit(self):
        family = make_family((Burst((3,), 1),), 1)
        certificate = materialize(family.program)
        self.assertEqual((certificate.steps, certificate.depth, certificate.least), (7, 8, 7))
        self.assertEqual(replay_family(family)['endpoint'], 5)
        self.assertTrue(contains(family, 7))
        self.assertTrue(contains(family, 263))
        self.assertFalse(contains(family, 135))
        # 135 follows the same seven parity bits, but its endpoint86 is even:
        # the claimed one-step connector was not maximal on that coarser class.
        coarse = make_certificate(7, 7, certificate.word, certificate.lower_bound)
        self.assertTrue(check_certificate(coarse).accepted)
        current = 135
        for _ in coarse.word:
            current = shortcut(current)
        self.assertEqual(current, 86)
        corrupted = replace(family.program, depth=7)
        self.assertFalse(check_program(corrupted).accepted)
        self.assertFalse(check_family(replace(family, program=corrupted)))
        parsed = recognize(135)
        self.assertTrue(parsed.accepted)
        self.assertEqual(parsed.connector['length'], 2)
        self.assertEqual(parsed.endpoint, 43)
        self.assertEqual(parsed.family.program.depth, parsed.consumed_steps + 1)

    def test_connector_cap_is_a_real_original_input_guard(self):
        for a in (3, 4, 5):
            b = 3 ** a - 3
            numerator = (1 << a) * ((1 << (3 ** a)) + 1)
            self.assertEqual(numerator % (3 ** (a + 1)), 0)
            n = numerator // (3 ** (a + 1)) - 1
            family = make_family((Burst((a,), 1),), b)
            parsed = recognize(n)
            self.assertGreaterEqual(family.program.lower_bound, 1 << (b - 1))
            if a < 5:
                self.assertEqual(b, n.bit_length())
                self.assertTrue(contains(family, n))
                self.assertTrue(parsed.accepted)
                self.assertEqual(parsed.endpoint, 1)
            else:
                self.assertEqual((b, n.bit_length()), (240, 239))
                self.assertFalse(contains(family, n))
                self.assertFalse(parsed.accepted)
                self.assertIn('bit-length guard', parsed.reason)
                self.assertEqual(previous_select(n).status, 'certified')
                self.assertEqual(select_certificate(n).status, 'certified')

    def test_three_entire_new_cylinders_and_exact_named_tiers(self):
        expected = ((77304607, 72, 74380114), (112449563, 73, 108195508),
                    (128776443, 74, 123904729))
        for t, (least, cutoff, endpoint) in enumerate(expected):
            family = bridge_family((2,) * t, (2,) * (2 - t), 3, 4)
            self.assertEqual((family.program.depth, family.program.odd_steps), (27, 17))
            self.assertEqual((family.program.least, family.program.lower_bound), (least, cutoff))
            self.assertEqual(replay_family(family)['endpoint'], endpoint)
            for lift in (0, 1, 3):
                n = least + lift * (1 << 27)
                self.assertEqual(previous_select(n).status, 'coverage_gap')
                self.assertEqual(resolve(n, 3).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, 4).selection.status, 'certified')
                parsed = recognize(n)
                self.assertTrue(parsed.accepted)
                self.assertEqual(len(parsed.bursts), 2)
                self.assertEqual(parsed.connector['length'], 1)
                self.assertGreater(parsed.tail_records[0]['endpoint'], n)
                self.assertGreater(parsed.connector['endpoint'], n)
                self.assertTrue(check_transport(select_certificate(n).transport).accepted)
        longer = recognize(expected[-1][0])
        self.assertEqual((longer.bursts[-1].tail_pairs, longer.consumed_steps), (5, 29))

    def test_earlier_success_and_no_connector_conservativity(self):
        family = make_family((Burst((2,), 1), Burst((3,), 4)), 1)
        replay = replay_family(family)
        self.assertEqual(replay['earliest_success_stage'], 'tail_1')
        parsed = recognize(family.program.least)
        self.assertTrue(parsed.accepted)
        self.assertEqual(len(parsed.bursts), 1)
        self.assertIsNone(parsed.connector)
        for n in range(2, 1501):
            previous = previous_raw(n)
            if previous.accepted:
                new = recognize(n)
                self.assertTrue(new.accepted)
                self.assertEqual(new.endpoint, previous.endpoint)
                self.assertEqual(new.bursts, previous.bursts)
                self.assertIsNone(new.connector)

    def test_public_fallback_preserves_prior_adaptive_successes(self):
        for n in (1, 159, 327, 1819, 116507, 303, 305147, 23379963,
                  9709639, 878598139, 10444635, 46435143):
            previous, new = previous_select(n), select_certificate(n)
            self.assertIn(previous.status, ('certified', 'terminal'))
            self.assertEqual(new.status, previous.status)
        self.assertFalse(recognize(10444635).accepted)
        self.assertEqual(select_certificate(10444635).status, 'certified')

    def test_reset_connectors_remaining_gaps_and_natural_budget(self):
        for j in (2, 4, 6, 8, 10):
            n = ((1 << (6 * j + 2)) - 13) // 9
            result = recognize(n)
            self.assertIsNotNone(result.connector)
            self.assertEqual(result.connector['length'], (j & -j).bit_length() - 1)
            self.assertGreater(result.connector['endpoint'], n)
        for j in (6, 14, 22, 30):
            n = ((1 << (6 * j + 2)) - 13) // 9
            result = recognize(n)
            self.assertFalse(result.accepted)
            self.assertEqual(result.connector['endpoint'] % 4, 1)
            self.assertIn('cannot begin', result.reason)
        self.assertEqual(select_certificate(703).status, 'coverage_gap')
        for n in tuple(range(2, 1501)) + (77304607, 128776443):
            result = recognize(n)
            self.assertLessEqual(result.consumed_steps, result.bit_budget)
            self.assertLessEqual(result.phase_reads, result.bit_budget // 3 + 1)
            self.assertTrue(all(0 <= after < before for before, after in result.dependency_trace))
            if result.accepted:
                self.assertLess(result.consumed_steps, 39 * n.bit_length())
                self.assertEqual(result.family.program.steps, result.consumed_steps)

    def test_malformed_programs_and_changed_guards_are_rejected(self):
        family = bridge_family((), (2, 2), 3, 4)
        for changed in (
            replace(family, connector_length=2),
            replace(family, program=replace(family.program, offset=family.program.offset + 1)),
            replace(family, program=replace(family.program, residue=family.program.residue ^ 1)),
            replace(family, program=replace(family.program, lower_bound=2)),
            Family((42,), 1, family.program),
        ):
            self.assertFalse(check_family(changed))
        for nodes in ((Node('even', 0),), (Node('even', True),),
                      (Node('sequence', children=(0,)),), (Node('mystery', 1),)):
            with self.assertRaises(ValueError):
                summaries(nodes)
        for value in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                recognize(value)
        for b in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                make_family((Burst((3,), 1),), b)
        with self.assertRaises(ValueError):
            make_family((Burst((3,), 1),) * 3, 1)
        with self.assertRaises(ValueError):
            replay_family(family, family.program.least + 1)


if __name__ == '__main__':
    unittest.main()
