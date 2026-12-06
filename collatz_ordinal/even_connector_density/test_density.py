import unittest
from fractions import Fraction
from itertools import product

from .density import (composition_count, density_bounds, finite_density,
                      minimum_contracting_tail, one_double_zero_prefix_cover, prefix_moment)


class ConnectorDensityTests(unittest.TestCase):
    def test_phase_groups_and_splits_match_literal_small_enumeration(self):
        for m in range(1, 5):
            minimum = 2 * m + 1
            for s in range(minimum, minimum + 4):
                count = 0
                bounds = [2] * (m - 1) + [3]
                for phases in product(*(range(a, a + s - minimum + 1) for a in bounds)):
                    if sum(phases) == s:
                        for split in range(m):
                            self.assertLessEqual(split, len(phases) - 1)
                            count += 1
                self.assertEqual(count, composition_count(s, m))
        self.assertEqual(composition_count(7, 3), 3)
        self.assertEqual(finite_density(7), Fraction(3, 1 << 27))

    def test_tail_minimality_and_exact_bounds(self):
        for m in range(1, 12):
            for s in range(2 * m + 1, 2 * m + 12):
                q = minimum_contracting_tail(s, m)
                linear = next(i for i in range(4, 2 * s + 1)
                              if 3 ** (s + 6 + i) < 2 ** (s + m + 9 + 2 * i))
                self.assertEqual(q, linear)
                self.assertGreater(5 * q, s + 12)
                self.assertLessEqual(q, 2 * s)

    def test_uniform_prefix_cover_bounds_literal_binary_words(self):
        for depth in range(13):
            count = 0
            for bits in product('01', repeat=depth):
                pairs = sum(bits[i] == bits[i + 1] == '0' for i in range(depth - 1))
                if pairs <= 1:
                    count += 1
            self.assertLessEqual(Fraction(count, 1 << depth), one_double_zero_prefix_cover(depth))
        self.assertLess(one_double_zero_prefix_cover(256), Fraction(1, 10 ** 12))

    def test_moment_and_rigorous_interval_refinement(self):
        self.assertEqual(prefix_moment(1), Fraction(1, 128))
        self.assertEqual(prefix_moment(3), Fraction(5, 864))
        for floor in (1, 3, 5):
            coarse, fine = density_bounds(32, floor), density_bounds(64, floor)
            self.assertLessEqual(coarse.lower, fine.lower)
            self.assertLessEqual(fine.upper, coarse.upper)
            self.assertGreater(fine.width, 0)
        uniform_subunion = Fraction(383, 31 * 65025 * (1 << 27))
        self.assertGreater(density_bounds(64, 3).lower, uniform_subunion)

    def test_invalid_parameters(self):
        for args in ((3, 0), (3, 2), (True, 1)):
            with self.assertRaises(ValueError):
                minimum_contracting_tail(*args)
        for args in ((2, 3), (32, 0), (32, True)):
            with self.assertRaises(ValueError):
                density_bounds(*args)
        with self.assertRaises(ValueError):
            one_double_zero_prefix_cover(-1)


if __name__ == '__main__':
    unittest.main()
