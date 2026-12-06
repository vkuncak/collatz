import unittest
from decimal import Decimal
from fractions import Fraction

from collatz_ordinal.adaptive_dependencies.program import expand
from collatz_ordinal.arithmetic.certificates import affine_word, make_certificate, check_certificate
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_dependencies.density import density_bounds as cycle_six_bounds
from collatz_ordinal.sharpened_families.families import phase_ladder_family
from .density import (
    composition_count, density_bounds, finite_density, gain_over_cycle_six,
    minimum_contracting_tail, tail_bound,
)
from .program import contains, make_family


def groups_with_total(total, count):
    if count == 1:
        if total >= 3:
            yield (), total
        return
    for first in range(2, total - (2 * (count - 2) + 3) + 1):
        for remaining, h in groups_with_total(total - first, count - 1):
            yield (first,) + remaining, h


class TerminalDensityTests(unittest.TestCase):
    def test_minimal_tail_exact_comparison_and_independent_bounds(self):
        for s in range(3, 81):
            for m in range(1, (s - 1) // 2 + 1):
                q = minimum_contracting_tail(s, m)
                self.assertGreaterEqual(q, 4)
                self.assertLessEqual(q, 2 * s)
                self.assertGreater(5 * q, s)
                self.assertLess(3 ** (s + q), 1 << (s + m + 2 * q))
                if q > 4:
                    self.assertGreaterEqual(3 ** (s + q - 1),
                                            1 << (s + m + 2 * q - 2))
        for arguments in ((2, 1), (5, 3), (3, 0), (True, 1), (3, True)):
            with self.assertRaises(ValueError):
                minimum_contracting_tail(*arguments)

    def test_composition_formula_and_finite_density_against_explicit_groups(self):
        for maximum in (7, 10, 14):
            totals = {0: Fraction(), 3: Fraction()}
            for s in range(3, maximum + 1):
                for m in range(1, (s - 1) // 2 + 1):
                    groups = tuple(groups_with_total(s, m))
                    self.assertEqual(len(groups), composition_count(s, m))
                    q = minimum_contracting_tail(s, m)
                    for phases, h in groups:
                        family = make_family(phases, h, q)
                        self.assertEqual(family.program.depth, s + m + 2 * q)
                        weight = Fraction(1, 1 << family.program.depth)
                        totals[0] += weight
                        if m >= 4:
                            totals[3] += weight
            self.assertEqual(finite_density(maximum), totals[0])
            self.assertEqual(finite_density(maximum, 3), totals[3])

    def test_canonical_groups_are_prefix_free_and_larger_tails_are_nested(self):
        canonical_words = []
        for s in range(3, 11):
            for m in range(1, (s - 1) // 2 + 1):
                q = minimum_contracting_tail(s, m)
                for phases, h in groups_with_total(s, m):
                    family = make_family(phases, h, q)
                    word = expand(family.program.nodes, family.program.root)
                    self.assertNotIn('00', word)
                    for previous in canonical_words:
                        self.assertFalse(previous.startswith(word) or word.startswith(previous))
                    canonical_words.append(word)
                    for extra in (1, 3):
                        child = make_family(phases, h, q + extra)
                        self.assertEqual(child.program.residue % (1 << family.program.depth),
                                         family.program.residue)
                        self.assertLessEqual(child.program.lower_bound, family.program.lower_bound)
                        n = child.program.least
                        if not contains(family, n):
                            self.assertLess(n, family.program.lower_bound)

    def test_weight_generating_function_and_rational_tail(self):
        coefficients = {0: Fraction(), 1: Fraction(), 2: Fraction()}
        for s in range(3, 31):
            value = sum((Fraction(composition_count(s, m), 1 << (s + m))
                         for m in range(1, (s - 1) // 2 + 1)), Fraction())
            expected = Fraction(1, 16) if s == 3 else coefficients[s - 1] / 2 + coefficients[s - 2] / 8
            self.assertEqual(value, expected)
            coefficients[s] = value
        z = Fraction(4, 3)
        prefix = z ** 2 / (8 * (1 - z / 2))
        full = z ** 3 / (16 * (1 - z / 2 - z ** 2 / 8))
        self.assertEqual(prefix, Fraction(2, 3))
        self.assertEqual(full, Fraction(4, 3))
        for cutoff in (12, 32, 128):
            for r in (0, 3):
                q_lower = max(4, (cutoff + 1) // 5 + 1)
                expected = Fraction(2, 3) ** r * Fraction(3, 4) ** cutoff / (1 << (2 * q_lower))
                self.assertEqual(tail_bound(cutoff, r), expected)
                self.assertLessEqual(expected, Fraction(2, 3) ** r * Fraction(3, 4) ** cutoff / 256)

    def test_intervals_outward_rounding_and_gain_over_cycle_six(self):
        for r in (0, 3):
            early, later = density_bounds(32, r), density_bounds(64, r)
            self.assertLess(early.lower, later.lower)
            self.assertLess(later.upper, early.upper)
            self.assertEqual(later.width, tail_bound(64, r))
            display = later.as_dict(35)
            self.assertLessEqual(Fraction(Decimal(display['outward_rounded_decimal_lower'])), later.lower)
            self.assertGreaterEqual(Fraction(Decimal(display['outward_rounded_decimal_upper'])), later.upper)
        current, previous = density_bounds(128, 3), cycle_six_bounds(32, 3)
        gain = gain_over_cycle_six(128, 32)
        self.assertEqual(gain.lower, current.lower - previous.upper)
        self.assertEqual(gain.upper, current.upper - previous.lower)
        self.assertGreater(gain.lower, 0)

    def test_previous_grammar_containment_and_small_tail_scope(self):
        for phases, h in (((), 3), ((2,) * 4, 3), ((3,), 4), ((2, 5), 9), ((3, 2, 4), 11)):
            old = phase_ladder_family(phases, h).transport.certificate
            new = make_family(phases, h, 2 * h)
            self.assertEqual(new.program.depth, old.depth)
            self.assertEqual(new.program.residue, old.residue)
            self.assertLessEqual(new.program.lower_bound, old.least)
            for q in (0, 1, 3):
                n = old.least + q * (1 << old.depth)
                self.assertTrue(contains(new, n))
        # The only contracting h>=3 cases with fewer than four pairs
        # are h3, q2/t0 or q3/t0,1,2. They add no acceptance beyond S3.
        for q, t in ((2, 0), (3, 0), (3, 1), (3, 2)):
            word = '110' * t + '1110' + '10' * q
            affine = affine_word(word)
            delta = (1 << affine.steps) - 3 ** affine.odd_steps
            self.assertGreater(delta, 0)
            cutoff = max(2, affine.offset // delta + 1)
            certificate = make_certificate(affine.steps, affine.residue, word, cutoff)
            self.assertTrue(check_certificate(certificate).accepted)
            for lift in (0, 1, 3):
                n = certificate.least + lift * (1 << certificate.depth)
                self.assertEqual(resolve(n, 3).selection.status, 'certified')


if __name__ == '__main__':
    unittest.main()
