import unittest
from decimal import Decimal
from fractions import Fraction
from unittest.mock import patch

from collatz_ordinal.adaptive_dependencies.parser import recognize as old_recognize
from collatz_ordinal.adaptive_dependencies.parser import select_certificate as old_select
from collatz_ordinal.adaptive_dependencies.program import check_program, materialize
from collatz_ordinal.arithmetic.certificates import affine_word, make_certificate, check_certificate
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_families.families import (
    admitted_phase_lists, bank_exclusion_audit, phase_ladder_family, recommended_tail,
    reset_obstruction, least_representative_above_tier,
)
from collatz_ordinal.switching_families.families import seed_suffix_transfers
from collatz_ordinal.transport.transport import check_transport, SEED_TAIL
from .density import density_bounds, fixed_h_density, finite_band_density
from .parser import recognize, select_certificate
from .program import family_program


class SharpenedDependencyTests(unittest.TestCase):
    def test_full_frozen_bank_and_whole_cylinder_exclusion(self):
        words = tuple(transfer.transport.certificate.word for transfer in seed_suffix_transfers())
        odd = tuple(word for word in words if word[0] == '1')
        self.assertEqual((len(words), len(odd)), (58, 36))
        self.assertTrue(all(word.endswith('00') for word in odd))
        self.assertTrue(all('10101010' not in word for word in words))
        audit = bank_exclusion_audit()
        self.assertEqual(audit['longest_initial_alternating_prefix'], 6)
        for phases, h in (((), 3), ((2,), 3), ((2, 2), 5), ((2, 5), 9)):
            certificate = phase_ladder_family(phases, h).transport.certificate
            for actual_prefix in (certificate.word, '10' * (2 * h)):
                self.assertNotIn('00', actual_prefix)
                self.assertIn('10101010', actual_prefix)
                for bank in odd:
                    self.assertFalse(bank.startswith(actual_prefix) or actual_prefix.startswith(bank))
        # The terminal h=5 case agrees with more of the old pumped seed
        # than other terminal runs, but its fourth tail bit still differs.
        self.assertEqual(SEED_TAIL[:9], ('1' * 5 + '0' + '10' * 10)[:9])
        self.assertNotEqual(SEED_TAIL[:10], ('1' * 5 + '0' + '10' * 10)[:10])

    def test_h_two_is_a_whole_class_counterexample_to_tier_one(self):
        word = '110' + '10' * 4
        full = make_certificate(len(word), affine_word(word).residue, word)
        base = make_certificate(5, 11, '11010')
        self.assertTrue(check_certificate(full).accepted)
        self.assertTrue(check_certificate(base).accepted)
        self.assertEqual(full.residue % 32, 11)
        for q in range(3):
            n = full.least + q * (1 << full.depth)
            self.assertEqual(resolve(n, 0).selection.status, 'certified')
        with self.assertRaises(ValueError):
            family_program((), 2)

    def test_parser_and_compressed_certificate_agree_on_sharp_classes(self):
        cases = (((), 3), ((2,), 3), ((2, 2), 3), ((2,) * 3, 3), ((2,) * 4, 3),
                 ((3,), 4), ((2, 2), 5), ((2, 5), 9), ((3, 2, 4), 11))
        for phases, h in cases:
            family = phase_ladder_family(phases, h)
            flat = family.transport.certificate
            compressed = family_program(phases, h)
            self.assertEqual(materialize(compressed), flat)
            for q in (0, 1, 3):
                n = flat.least + q * (1 << flat.depth)
                parsed = recognize(n)
                self.assertTrue(parsed.accepted)
                self.assertEqual((parsed.phase_lengths, parsed.final_odd_run), (phases, h))
                self.assertEqual(parsed.successful_level, len(phases) + 1)
                self.assertLess(parsed.consumed_prefix_bits, parsed.bit_budget)
                self.assertLess(parsed.successful_level, n.bit_length())
                self.assertTrue(all(0 <= after < before for before, after in parsed.dependency_trace))
                self.assertTrue(check_transport(select_certificate(n).transport).accepted)
        proof = family_program((3,) * 20, 80)
        with patch('collatz_ordinal.adaptive_dependencies.program.expand',
                   side_effect=AssertionError('checker must remain compressed')):
            self.assertTrue(check_program(proof).accepted)

    def test_small_threshold_exact_tiers_and_concrete_new_minimum(self):
        for phases, h in (((), 3), ((2,), 3), ((2, 2), 3), ((2, 2), 5), ((3,), 4)):
            certificate = phase_ladder_family(phases, h).transport.certificate
            for q in (0, 1):
                n = certificate.least + q * (1 << certificate.depth)
                self.assertEqual(resolve(n, len(phases)).selection.status, 'coverage_gap')
                self.assertEqual(resolve(n, len(phases) + 1).selection.status, 'certified')
        least = least_representative_above_tier(3)
        self.assertEqual(least['least_input'], 23379963)
        n = least['least_input']
        self.assertEqual(resolve(n, 3).selection.status, 'coverage_gap')
        self.assertEqual(resolve(n, 4).selection.status, 'coverage_gap')
        self.assertEqual(resolve(n, 5).selection.status, 'certified')
        self.assertEqual(select_certificate(n).status, 'certified')
        self.assertFalse(old_recognize(n).accepted)
        self.assertEqual(old_select(n).status, 'coverage_gap')

    def test_density_composition_counts_against_independent_parameter_enumeration(self):
        self.assertEqual(fixed_h_density(3), Fraction(4681, 1 << 28))
        self.assertEqual(fixed_h_density(3, 3), Fraction(9, 1 << 28))
        for h in range(3, 8):
            lists = tuple(admitted_phase_lists(h))
            for minimum in (0, 1, 3):
                direct = sum((Fraction(1, 1 << (sum(phases) + len(phases) + 5 * h + 1))
                              for phases in lists if len(phases) >= minimum), Fraction())
                self.assertEqual(fixed_h_density(h, minimum), direct)

    def test_density_rational_tails_and_exact_previous_selector_gain(self):
        for minimum in (0, 3):
            earlier = density_bounds(8, minimum)
            later = density_bounds(16, minimum)
            self.assertLessEqual(earlier.lower, later.lower)
            self.assertLessEqual(later.upper, earlier.upper)
            self.assertEqual(later.upper - later.lower, later.tail_bound)
            self.assertEqual(later.tail_bound,
                             Fraction(128, 93 * (1 << (5 * 16 + 6 + 2 * minimum))))
            displayed = later.as_dict(30)
            self.assertLessEqual(Fraction(Decimal(displayed['outward_rounded_decimal_lower'])), later.lower)
            self.assertGreaterEqual(Fraction(Decimal(displayed['outward_rounded_decimal_upper'])), later.upper)
        exact_gain = finite_band_density(3, 58, 3)
        total_increment = density_bounds(58, 3)
        self.assertEqual(exact_gain, total_increment.lower)
        self.assertGreater(exact_gain, Fraction(9, 1 << 28))
        self.assertLess(total_increment.upper - exact_gain, Fraction(1, 10 ** 90))

    def test_preservation_complement_and_total_parser_bound(self):
        for n in (1, 159, 327, 1819, 116507):
            self.assertEqual(select_certificate(n), old_select(n))
        for phases in ((), (3,), (2, 3) * 10):
            h = max(59, recommended_tail(phases))
            n = phase_ladder_family(phases, h).transport.certificate.least
            self.assertTrue(old_recognize(n).accepted)
            self.assertTrue(recognize(n).accepted)
            self.assertEqual(select_certificate(n).certificate, old_select(n).certificate)
        for j in (1, 2, 3, 10, 30):
            parsed = recognize(reset_obstruction(j)['start'])
            self.assertFalse(parsed.accepted)
            self.assertEqual(parsed.phase_lengths, (2, 6 * j - 1))
        for n in range(2, 1501):
            parsed = recognize(n)
            self.assertLessEqual(parsed.consumed_prefix_bits, parsed.bit_budget)
            self.assertLessEqual(parsed.phase_reads, parsed.bit_budget // 3 + 1)
            self.assertTrue(all(0 <= after < before for before, after in parsed.dependency_trace))
        for n in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                recognize(n)


if __name__ == '__main__':
    unittest.main()
