import unittest
from dataclasses import replace
from fractions import Fraction

from collatz_ordinal.arithmetic.certificates import check_certificate
from collatz_ordinal.even_connector.parser import recognize, select_certificate
from collatz_ordinal.even_connector.program import (
    Burst, make_family as compressed_family, materialize,
)
from collatz_ordinal.multi_burst.parser import select_adaptive as previous_select
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import contains
from .arithmetic import (
    BurstSpec, bridge_bank_exclusion_audit, bridge_family, check_bridge,
    check_flat_family, check_ladder, even_reset_connector, flat_family,
    fresh_catalog_audit, ladder_endpoint, ladder_family, long_connector_exception,
    replay_bridge, replay_family, replay_ladder, three_cylinder_density,
    uniform_strict_gain_density,
)


class ConnectorArithmeticTests(unittest.TestCase):
    def test_flat_and_compressed_programs_agree_with_full_guards(self):
        cases = (((BurstSpec((3,), 1),), 1),
                 ((BurstSpec((3,), 1),), 2),
                 ((BurstSpec((2,), 1),), 0),
                 ((BurstSpec((5,), 1), BurstSpec((2, 2, 3), 4)), 1),
                 ((BurstSpec((3,), 1), BurstSpec((2, 2, 3), 4)), 0))
        for bursts, b in cases:
            flat = flat_family(bursts, b)
            compressed = compressed_family(tuple(Burst(row.phase_lengths, row.tail_pairs) for row in bursts), b)
            self.assertEqual(materialize(compressed.program), flat.certificate)
            self.assertTrue(check_certificate(flat.certificate).accepted)
            for lift in (0, 1, 3):
                n = flat.certificate.least + lift * (1 << flat.certificate.depth)
                replay = replay_family(flat, n)
                self.assertLess(replay['endpoint'], n)
                self.assertLess(replay['full_word_length'], replay['complete_length_budget'])

    def test_maximal_even_endpoint_requires_an_extra_residue_bit(self):
        family = flat_family((BurstSpec((3,), 1),), 1)
        self.assertEqual((family.certificate.steps, family.certificate.depth,
                          family.certificate.least), (7, 8, 7))
        self.assertEqual(replay_family(family)['endpoint'], 5)
        self.assertFalse(contains(family.certificate, 7 + (1 << 7)))
        self.assertTrue(contains(family.certificate, 7 + (1 << 8)))
        weakened = replace(family, certificate=replace(family.certificate, depth=7))
        self.assertFalse(check_flat_family(weakened))
        self.assertEqual(recognize(7).status, 'recognized')

    def test_three_whole_new_cylinders_and_exact_special_tier(self):
        cases = (((), (2, 2), 77304607, 72, 74380114),
                 ((2,), (2,), 112449563, 73, 108195508),
                 ((2, 2), (), 128776443, 74, 123904729))
        for first, second, residue, cutoff, endpoint in cases:
            family = bridge_family(first, second, 3, 4)
            self.assertEqual((family.certificate.depth, family.certificate.residue,
                              family.certificate.lower_bound), (27, residue, cutoff))
            self.assertEqual(replay_bridge(family)['endpoint'], endpoint)
            for lift in (0, 1, 3):
                n = residue + lift * (1 << 27)
                self.assertEqual(previous_select(n).status, 'coverage_gap')
                self.assertEqual(resolve(n, 3).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, 4).selection.status, 'certified')
                self.assertEqual(select_certificate(n).status, 'certified')
                self.assertEqual(replay_bridge(family, n)['minimum_frozen_tier'], 4)
        self.assertEqual(three_cylinder_density(), Fraction(3, 1 << 27))

    def test_general_preliminary_lists_inherit_exact_tier_proof(self):
        for first, second, h, q in (((), (), 3, 6), ((3,), (), 4, 8),
                                    ((), (4,), 5, 10), ((2, 5), (3,), 7, 20),
                                    ((5,), (2, 5), 8, 24)):
            family = bridge_family(first, second, h, q)
            self.assertTrue(check_bridge(family))
            for lift in (0, 1):
                n = family.certificate.least + lift * (1 << family.certificate.depth)
                replay = replay_bridge(family, n)
                self.assertGreater(replay['connector']['endpoint'], n)
                self.assertEqual(resolve(n, family.minimum_tier - 1).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, family.minimum_tier).selection.status, 'certified')

    def test_uniform_closed_endpoint_and_unbounded_final_tail_work(self):
        for t, s, h in ((0, 0, 3), (1, 0, 4), (0, 2, 5), (2, 0, 5),
                        (3, 2, 8), (4, 4, 11), (12, 0, 15)):
            family = ladder_family(t, s, h)
            self.assertTrue(check_ladder(family))
            for lift in (0, 1):
                n = family.certificate.least + lift * (1 << family.certificate.depth)
                replay = replay_ladder(family, n)
                self.assertEqual(ladder_endpoint(family, n), replay['endpoint'])
                self.assertGreater(replay['after_h_final_pairs'], n)
                self.assertEqual(family.minimum_tier, t + s + 2)
                self.assertTrue(recognize(n).accepted)
        x = Fraction(1, 256)
        expected = Fraction(1, 31 * (1 << 20)) * x * x * (3 - 2 * x) / (1 - x) ** 2
        self.assertEqual(uniform_strict_gain_density(), expected)

    def test_new_single_zero_block_bank_and_pump_exclusion(self):
        audit = fresh_catalog_audit()
        self.assertEqual((audit['bank_size'], audit['odd_bank_size']), (58, 36))
        self.assertGreaterEqual(audit['seed_separated_multi_zero_blocks'], 2)
        for first, second, h, q in (((), (), 3, 6), ((2, 2), (), 5, 10),
                                    ((2, 5), (3,), 5, 20), ((5,), (2, 5), 8, 24)):
            family = bridge_family(first, second, h, q)
            checked = bridge_bank_exclusion_audit(family)
            self.assertEqual(checked['compatible_odd_bank_words'], [])
            self.assertGreater(checked['prefix_ending_00_multiplier'], checked['prefix_ending_00_denominator'])

    def test_even_reset_connector_and_uniform_remaining_one_run_gap(self):
        for j in (2, 4, 6, 8, 10, 14, 22, 30):
            data = even_reset_connector(j)
            self.assertTrue(data['connector_within_original_bit_budget'])
            self.assertTrue(data['connector_endpoint_above_original'])
            if j % 8 == 6:
                self.assertEqual(data['next_odd_run'], 1)
                self.assertEqual(data['raw_status_proved'], 'coverage_gap_second_run_one')
                self.assertFalse(recognize(data['original_start']).accepted)
        # Raw-language failure does not erase the unchanged structural fallback.
        self.assertEqual(select_certificate(even_reset_connector(2)['original_start']).status, 'certified')

    def test_connector_cap_is_a_real_guard_not_a_universal_assumption(self):
        for a in (5, 6, 7):
            data = long_connector_exception(a)
            self.assertLess(data['original_bit_length'], data['connector_length'])
            self.assertFalse(recognize(data['original_start']).accepted)
            self.assertIn('connector', recognize(data['original_start']).reason)
            self.assertEqual(previous_select(data['original_start']).status, 'certified')
            self.assertEqual(select_certificate(data['original_start']).status, 'certified')
            family = flat_family((BurstSpec((a,), 1),), data['connector_length'])
            self.assertGreater(family.certificate.lower_bound, data['original_start'])
            self.assertFalse(contains(family.certificate, data['original_start']))

    def test_invalid_and_tampered_records_are_rejected(self):
        family = bridge_family((2,), (2,), 3, 4)
        for changed in (replace(family.flat, connector_length=2),
                        replace(family.flat, certificate=replace(family.certificate,
                                                                lower_bound=family.certificate.lower_bound + 1))):
            self.assertFalse(check_flat_family(changed))
        for args in (((), (), 2, 4), ((), (), 3, 3), ((True,), (), 3, 4)):
            with self.assertRaises(ValueError):
                bridge_family(*args)
        for args in ((0, 0, 2), (True, 0, 3), (1, 1, 4)):
            with self.assertRaises(ValueError):
                ladder_family(*args)
        for args in (((), 1), ((BurstSpec((3,), 1),), -1), ((BurstSpec((3,), 1),), True)):
            with self.assertRaises(ValueError):
                flat_family(*args)


if __name__ == '__main__':
    unittest.main()
