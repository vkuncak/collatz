import unittest
from fractions import Fraction
from itertools import product

from collatz_ordinal.arithmetic.certificates import affine_word
from .density import (
    cylinder_depth, density_bounds, finite_density, long_group_prefix_cover,
    minimum_contracting_tail, tail_bound, uniform_subunion_density,
    composition_count, phase_density_bounds, phase_finite_density,
    phase_minimum_contracting_tail, phase_prefix_moment,
)


def word(k, q):
    return '110' * k + '111110100' + '10' * q


class DirectTailDensityTests(unittest.TestCase):
    def test_cutoffs_against_independent_affine_words(self):
        previous = 0
        for k in range(41):
            q = minimum_contracting_tail(k)
            valid = []
            for j in range(1, k + 3):
                affine = affine_word(word(k, j))
                if 3 ** affine.odd_steps < 1 << affine.steps:
                    valid.append(j)
            self.assertEqual(q, min(valid))
            self.assertGreaterEqual(q, previous)
            self.assertLessEqual(q, k + 2)
            self.assertEqual(cylinder_depth(k), len(word(k, q)))
            previous = q
        self.assertEqual(minimum_contracting_tail(3), 3)
        self.assertEqual(cylinder_depth(3), 24)
        self.assertEqual(affine_word(word(3, 3)).residue, 7571451)

    def test_group_disjointness_and_same_group_cylinder_nesting(self):
        cylinders = []
        for k in range(19):
            q = minimum_contracting_tail(k)
            current = affine_word(word(k, q))
            cylinders.append(current)
            for j in (q + 1, q + 2, q + 7):
                extended = affine_word(word(k, j))
                self.assertEqual(extended.residue % (1 << current.steps), current.residue)
            if k > 7:
                prefix = affine_word('110' * 8)
                self.assertEqual(current.residue % (1 << 24), prefix.residue)
        for i, first in enumerate(cylinders):
            for second in cylinders[i + 1:]:
                common_depth = min(first.steps, second.steps)
                self.assertNotEqual(first.residue % (1 << common_depth),
                                    second.residue % (1 << common_depth))
        self.assertEqual(long_group_prefix_cover(7), Fraction(1, 1 << 24))

    def test_geometric_subunion_and_initial_new_class(self):
        self.assertEqual(uniform_subunion_density(), Fraction(1, 31 * (1 << 23)))
        for start in (0, 3, 7):
            finite = sum((Fraction(1, 1 << (5 * k + 13)) for k in range(start, 23)),
                         Fraction(0))
            remainder = Fraction(32, 31 * (1 << (5 * 23 + 13)))
            self.assertEqual(finite + remainder, uniform_subunion_density(start))
        self.assertEqual(finite_density(3), Fraction(1, 1 << 24))
        self.assertGreater(density_bounds(32).lower, uniform_subunion_density())

    def test_omitted_tail_and_rigorous_interval_refinement(self):
        fine = density_bounds(256)
        for end in (3, 8, 16, 32, 64):
            bound = density_bounds(end)
            independent_sum = sum(
                (Fraction(1, 1 << len(word(k, minimum_contracting_tail(k)))))
                for k in range(3, end + 1))
            self.assertEqual(bound.lower, independent_sum)
            self.assertLessEqual(bound.lower, fine.lower)
            self.assertLessEqual(fine.upper, bound.upper)
            observed_tail = finite_density(end + 60) - finite_density(end)
            self.assertLessEqual(observed_tail, tail_bound(end))
        self.assertLess(fine.width, Fraction(1, 10 ** 280))

    def test_invalid_parameters(self):
        for k in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                minimum_contracting_tail(k)
        for args in ((2, 3), (32, -1), (32, True), (-1, 0)):
            with self.assertRaises(ValueError):
                density_bounds(*args)
        for function in (uniform_subunion_density, tail_bound, long_group_prefix_cover):
            with self.assertRaises(ValueError):
                function(-1)

    def test_general_phase_counts_by_literal_composition_enumeration(self):
        self.assertEqual(composition_count(0, 0), 1)
        self.assertEqual(composition_count(2, 0), 0)
        for m in range(1, 6):
            for s in range(2 * m, 2 * m + 5):
                lists = [a for a in product(range(2, s - 2 * (m - 1) + 1), repeat=m)
                         if sum(a) == s]
                self.assertEqual(len(lists), composition_count(s, m))
        self.assertEqual(phase_finite_density(6), Fraction(1, 1 << 24))
        self.assertEqual(phase_minimum_contracting_tail(0, 0), 2)

    def test_general_tail_minimality_and_uniform_bound(self):
        for m in range(1, 12):
            for s in range(2 * m, 2 * m + 12):
                q = phase_minimum_contracting_tail(s, m)
                linear = next(j for j in range(1, 2 * s + 3)
                              if 3 ** (s + 6 + j) < 1 << (s + m + 9 + 2 * j))
                self.assertEqual(q, linear)
                self.assertLessEqual(q, 2 * s + 2)
                self.assertGreater(5 * q, s + 6)
                if s == 2 * m:
                    self.assertEqual(q, minimum_contracting_tail(m))

    def test_general_exact_finite_sums_and_density_enclosures(self):
        literal = Fraction(0)
        for m in range(3, 6):
            for phases in product(range(2, 7), repeat=m):
                if sum(phases) > 10:
                    continue
                q = phase_minimum_contracting_tail(sum(phases), m)
                chronological = ''.join('1' * a + '0' for a in phases) + '111110100' + '10' * q
                literal += Fraction(1, 1 << len(chronological))
        self.assertEqual(literal, phase_finite_density(10))
        self.assertEqual(phase_prefix_moment(), Fraction(1, 576))
        for floor in (0, 3, 5):
            coarse, fine = phase_density_bounds(32, floor), phase_density_bounds(64, floor)
            self.assertLessEqual(coarse.lower, fine.lower)
            self.assertLessEqual(fine.upper, coarse.upper)
        self.assertGreater(phase_density_bounds(64).lower, density_bounds(64).upper)

    def test_general_bad_parameters(self):
        for args in ((-1, 0), (3, 2), (True, 0), (0, True), (1, 0)):
            with self.assertRaises(ValueError):
                phase_minimum_contracting_tail(*args)
        for args in ((-1, 3), (32, -1), (32, True)):
            with self.assertRaises(ValueError):
                phase_density_bounds(*args)


if __name__ == '__main__':
    unittest.main()
