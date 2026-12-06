import unittest
from fractions import Fraction
from itertools import combinations, product

from collatz_ordinal.terminal_ladders.density import finite_density as one_burst_density
from .density import composition_count, density_bounds, finite_density, minimum_contracting_tail


class MultiBurstDensityTests(unittest.TestCase):
    def test_composition_count_against_literal_small_phase_lists(self):
        for r in range(1, 4):
            for m in range(r, 5):
                for s in range(2 * m + r, 2 * m + r + 3):
                    counted = 0
                    for cuts in combinations(range(1, m), r - 1):
                        terminals = {position - 1 for position in cuts} | {m - 1}
                        bounds = [3 if position in terminals else 2 for position in range(m)]
                        for runs in product(*(range(bound, s - sum(bounds) + bound + 1) for bound in bounds)):
                            if sum(runs) == s:
                                counted += 1
                    self.assertEqual(composition_count(s, m, r), counted)

    def test_tail_threshold_is_minimal_and_satisfies_proved_bounds(self):
        for r in range(1, 5):
            for m in range(r, r + 5):
                for s in range(2 * m + r, 2 * m + r + 8):
                    q = minimum_contracting_tail(s, m, r)
                    exact = next(j for j in range(4, 2 * s + 1)
                                 if 3 ** (s + r - 1 + j) < 2 ** (s + m + 2 * r - 2 + 2 * j))
                    self.assertEqual(q, exact)
                    self.assertGreater(5 * q, s + r + 5)
                    self.assertLessEqual(q, 2 * s)

    def test_one_burst_specialization_matches_previous_independent_count(self):
        for maximum in (8, 16, 32):
            for phase_floor in (1, 2, 4):
                self.assertEqual(finite_density(maximum, 1, 1, phase_floor),
                                 one_burst_density(maximum, phase_floor - 1))

    def test_rigorous_intervals_refine_and_contain_later_partial_sums(self):
        for low_r, high_r, phase_floor in ((2, 2, 4), (3, 3, 4), (4, None, 4)):
            coarse = density_bounds(32, low_r, high_r, phase_floor)
            fine = density_bounds(64, low_r, high_r, phase_floor)
            self.assertLessEqual(coarse.lower, fine.lower)
            self.assertLessEqual(fine.upper, coarse.upper)
            self.assertLessEqual(fine.lower, coarse.upper)
            self.assertGreater(fine.width, 0)
        self.assertEqual(composition_count(11, 4, 3), 3)
        self.assertEqual(minimum_contracting_tail(11, 4, 3), 4)
        self.assertEqual(finite_density(11, 3, 3, 4), Fraction(3, 1 << 27))
        self.assertEqual(finite_density(12, 4, None, 4), Fraction(1, 1 << 32))

    def test_invalid_inputs_are_not_silently_counted(self):
        for args in ((3, 1, 2), (True, 1, 1), (2, 1, 1)):
            with self.assertRaises(ValueError):
                minimum_contracting_tail(*args)
        for args in ((2, 1, 1, 1), (10, 3, 2, 1), (10, True, 3, 1), (10, 1, None, 0)):
            with self.assertRaises(ValueError):
                finite_density(*args)


if __name__ == '__main__':
    unittest.main()
