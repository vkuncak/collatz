"""Bounded independent checks of the ordinal calibration implementation."""
import itertools
import unittest
from functools import lru_cache

from .polynomial import CantorPolynomial, bounded_copy_rank, copy_move, pending_rank


class PolynomialTests(unittest.TestCase):
    def test_comparison_and_normalization(self):
        self.assertEqual(CantorPolynomial((1, 0, 0)), CantorPolynomial((1,)))
        self.assertLess(CantorPolynomial((10**100,)), CantorPolynomial((0, 1)))
        self.assertLess(CantorPolynomial((9, 99, 3)), CantorPolynomial((0, 0, 4)))
        self.assertEqual(str(CantorPolynomial((4, 2, 3))), "omega^2*3 + omega*2 + 4")
        for invalid in [(-1,), (True,), (1.0,)]:
            with self.assertRaises(ValueError):
                CantorPolynomial(invalid)

    def test_unbounded_rule_samples_decrease(self):
        checked = 0
        for size in range(1, 5):
            for state in itertools.combinations_with_replacement(range(5), size):
                for index, rank in enumerate(state):
                    for copies in ([0] if rank == 0 else [0, 1, 2, 5, 100]):
                        child = copy_move(state, index, copies)
                        self.assertLess(pending_rank(child), pending_rank(state))
                        checked += 1
        self.assertGreater(checked, 1000)

    def test_bounded_exact_rank_independently(self):
        # Exhaustively evaluate the recurrence on small capped-copy states.
        # It is deliberately independent of the formula for the rank.
        for cap in range(3):
            @lru_cache(None)
            def actual(state):
                values = []
                for index, rank in enumerate(state):
                    for copies in range(1 if rank == 0 else cap + 1):
                        child = tuple(sorted(copy_move(state, index, copies)))
                        values.append(actual(child) + 1)
                return max(values, default=0)

            for size in range(4):
                for state in itertools.combinations_with_replacement(range(3), size):
                    self.assertEqual(actual(state), bounded_copy_rank(state, cap))


if __name__ == "__main__":
    unittest.main()
