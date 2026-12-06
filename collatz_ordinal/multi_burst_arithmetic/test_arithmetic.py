"""Independent arithmetic, guard, tier and adaptive-cap checks for Cycle10."""

from dataclasses import replace
from fractions import Fraction
import unittest

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.arithmetic.certificates import shortcut
from collatz_ordinal.multi_burst.parser import (
    budget_fraction, recognize, recognize_adaptive, select_adaptive, select_certificate,
)
from collatz_ordinal.multi_burst.program import (
    Burst, delayed_terminal_family as compressed_delayed, make_family,
)
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.two_burst.parser import select_certificate as cycle9_select
from collatz_ordinal.two_burst_arithmetic.arithmetic import BurstSpec, reset_first_tail

from .arithmetic import (
    FlatFamily, adaptive_gain_over_three_density, check_flat_family,
    check_guarded_family, check_ladder, default_three_gain_density,
    delayed_terminal_family, flat_family, frozen_catalog_audit,
    ladder_endpoint, ladder_family, ladder_strict_gain_density,
    length_budget, phase_delimited_family, replay_family,
    replay_guarded_family, replay_ladder,
)


CASES = (
    (((3,),), 4),
    (((3,), (2, 3)), 4),
    (((3,), (3,), (2, 3)), 4),
    (((5,), (2, 3)), 8),
    (((2, 5), (2, 3), (2, 4)), 10),
    (((2, 3), (4, 3), (5,)), 12),
    (((2, 2, 5), (2, 5), (3,)), 14),
)


class ArithmeticTests(unittest.TestCase):
    def test_general_subclass_compressed_and_actual_parity(self):
        for lists, q in CASES:
            family = phase_delimited_family(lists, q)
            compressed = make_family(tuple(Burst(b.phase_lengths, b.tail_pairs) for b in family.flat.bursts))
            self.assertEqual(materialize(compressed.program), family.certificate)
            self.assertTrue(check_guarded_family(family))
            for lift in (0, 1):
                n = family.certificate.least + lift * (1 << family.certificate.depth)
                replay = replay_guarded_family(family, n)
                current = n
                for parity in family.certificate.word:
                    self.assertEqual(str(current % 2), parity)
                    current = shortcut(current)
                self.assertEqual(current, replay["endpoint"])
                self.assertGreaterEqual(n.bit_length(), family.minimum_bursts + 2)
                self.assertTrue(recognize_adaptive(n).accepted)

    def test_general_subclass_exact_minimum_burst_and_frozen_tier(self):
        for lists, q in CASES:
            family = phase_delimited_family(lists, q)
            n = family.certificate.least
            if family.minimum_bursts > 1:
                self.assertFalse(recognize(n, family.minimum_bursts - 1).accepted)
            parsed = recognize(n, family.minimum_bursts)
            self.assertTrue(parsed.accepted)
            self.assertEqual(parsed.minimum_bursts, family.minimum_bursts)
            for tier in range(family.minimum_tier):
                self.assertEqual(resolve(n, tier).selection.status, "coverage_gap")
            selected = resolve(n, family.minimum_tier).selection
            self.assertEqual(selected.status, "certified")
            self.assertTrue(family.certificate.word.startswith(selected.certificate.word))

    def test_uniform_affine_formula_and_input_derived_cap(self):
        parameters = ((0, 1, 3), (3, 1, 3), (0, 2, 3), (2, 2, 4),
                      (1, 3, 5), (0, 4, 6), (2, 5, 10), (0, 12, 22), (0, 20, 38))
        for t, R, h in parameters:
            family = ladder_family(t, R, h)
            self.assertTrue(check_ladder(family))
            for lift in (0, 1):
                n = family.certificate.least + lift * (1 << family.certificate.depth)
                replay = replay_ladder(family, n)
                self.assertEqual(ladder_endpoint(family, n), replay["endpoint"])
                parsed = recognize_adaptive(n)
                self.assertTrue(parsed.accepted)
                self.assertEqual(parsed.minimum_bursts, R)
                self.assertTrue(materialize(parsed.family.program).word.startswith(family.certificate.word))
                self.assertLessEqual(parsed.endpoint, replay["endpoint"])
                if R >= 2:
                    self.assertGreater(n.bit_length(), R)
                if h >= 6:
                    self.assertGreater(replay["after_h_final_pairs"], n)

    def test_uniform_exact_tiers_and_strict_adaptive_gain(self):
        for t, R, h in ((2, 2, 4), (1, 3, 5), (0, 4, 6), (0, 5, 8), (2, 5, 10)):
            family = ladder_family(t, R, h)
            n = family.certificate.least
            for tier in range(t + R):
                self.assertEqual(resolve(n, tier).selection.status, "coverage_gap")
            self.assertEqual(resolve(n, t + R).selection.status, "certified")
            self.assertEqual(select_certificate(n, R - 1).status, "coverage_gap")
            self.assertEqual(select_certificate(n, R).status, "certified")
            self.assertEqual(select_adaptive(n).status, "certified")
            if R >= 4:
                self.assertEqual(select_certificate(n, 3).status, "coverage_gap")

    def test_fixed_three_burst_new_class_and_delayed_helper(self):
        family = delayed_terminal_family(2, (2,), 3, 4)
        compressed = compressed_delayed(2, (2,), 3, 4)
        self.assertEqual(materialize(compressed.program), family.certificate)
        c = family.certificate
        self.assertEqual((c.steps, c.odd_steps, c.residue, c.least, c.lower_bound),
                         (27, 17, 46435143, 46435143, 78))
        self.assertEqual(replay_guarded_family(family)["endpoint"], 44678467)
        for lift in (0, 1, 3):
            n = c.least + lift * (1 << c.depth)
            self.assertEqual(cycle9_select(n).status, "coverage_gap")
            self.assertEqual(resolve(n, 3).selection.status, "coverage_gap")
            self.assertEqual(resolve(n, 4).selection.status, "certified")
            self.assertTrue(recognize(n, 3).accepted)

    def test_generic_carrier_does_not_claim_minimum_tier_or_count(self):
        # The full two-burst word is valid, but the first burst already
        # descends; the named subclass intentionally rejects its last a=2.
        generic = flat_family((BurstSpec((2,), 1), BurstSpec((2,), 1)))
        replay = replay_family(generic)
        self.assertEqual(replay["first_tail_below_original"], 1)
        self.assertEqual(recognize(generic.certificate.least, 2).minimum_bursts, 1)
        with self.assertRaises(ValueError):
            phase_delimited_family(((2,), (2,)), 4)
        with self.assertRaises(ValueError):
            phase_delimited_family(((3,),), 3)
        with self.assertRaises(ValueError):
            ladder_family(1, 3, 4)
        with self.assertRaises(ValueError):
            ladder_family(True, 3, 5)
        forged = replace(generic.certificate, offset=generic.certificate.offset + 1)
        self.assertFalse(check_flat_family(FlatFamily(generic.bursts, forged)))

    def test_exact_general_budget_and_catalog_premises(self):
        for R in (1, 2, 3, 8, 30):
            n = 12345
            numerator, denominator = budget_fraction(n, R)
            self.assertEqual(length_budget(n, R), Fraction(numerator, denominator))
        self.assertEqual(length_budget(12345, 1), 6 * (12345).bit_length())
        self.assertEqual(length_budget(12345, 2), 14 * (12345).bit_length())
        audit = frozen_catalog_audit()
        self.assertEqual((audit["bank_size"], audit["odd_bank_size"]), (58, 36))
        self.assertTrue(audit["every_pumped_word_avoids_four_pairs"])
        self.assertTrue(audit["every_pumped_word_ends_00"])

    def test_strict_density_formulas_and_uniform_reset_complement(self):
        self.assertEqual(ladder_strict_gain_density(3), Fraction(1, 7905 * 2 ** 28))
        self.assertEqual(default_three_gain_density(), Fraction(15811, 2121982279680))
        self.assertEqual(adaptive_gain_over_three_density(), Fraction(1, 7905 * 65535 * 2 ** 20))
        partial = sum((ladder_strict_gain_density(R) for R in range(4, 12)), Fraction())
        self.assertLess(partial, adaptive_gain_over_three_density())
        for j in (2, 4, 6, 8, 10, 30):
            n = reset_first_tail(j)["original_start"]
            for R in (1, 2, 3, 10):
                self.assertFalse(recognize(n, R).accepted)
            self.assertFalse(recognize_adaptive(n).accepted)
        self.assertEqual(select_adaptive(1819).status, "certified")


if __name__ == "__main__":
    unittest.main()
