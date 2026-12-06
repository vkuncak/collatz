import unittest

from collatz_ordinal.ordinals.polynomial import CantorPolynomial
from .models import (
    Call, capped_children, cofinal_setup_child, dependency, drain_children,
    exact_capped_rank, exact_unbounded_rank, finite_successor_oracle,
    maximal_capped_path, ordinal_successor,
)


class CallHeightTests(unittest.TestCase):
    def test_full_drain_rank_satisfies_exact_successor_recurrence(self):
        for level in range(1, 6):
            for anchor in (1, 3, 159):
                for current in range(1, 13):
                    parent = Call('drain', level, current, anchor)
                    children = drain_children(parent)
                    computed = max(ordinal_successor(exact_unbounded_rank(child)) for child in children)
                    self.assertEqual(computed, exact_unbounded_rank(parent))
                    self.assertTrue(all(dependency(child, parent) for child in children))
                    self.assertTrue(all(exact_unbounded_rank(child) < exact_unbounded_rank(parent)
                                        for child in children))

    def test_resolver_rank_has_constructive_unbounded_cofinal_witnesses(self):
        for level in range(1, 7):
            parent = Call('resolve', level, 159)
            self.assertEqual(exact_unbounded_rank(parent), CantorPolynomial((0, level)))
            for block in range(level):
                for finite in (0, 1, 23, 10 ** 100):
                    threshold = CantorPolynomial((finite, block))
                    child = cofinal_setup_child(parent, threshold)
                    self.assertTrue(dependency(child, parent))
                    self.assertLess(threshold, ordinal_successor(exact_unbounded_rank(child)))
                    self.assertLess(exact_unbounded_rank(child), exact_unbounded_rank(parent))
        self.assertEqual(exact_unbounded_rank(Call('resolve', 0, 1)), CantorPolynomial(()))

    def test_anchor_clipped_graph_is_a_different_model(self):
        parent = Call('drain', 1, 159, 159)
        self.assertEqual(exact_unbounded_rank(parent), CantorPolynomial((159,)))
        self.assertEqual(exact_unbounded_rank(parent, True), CantorPolynomial((1,)))
        below_anchor = Call('drain', 1, 158, 159)
        self.assertTrue(dependency(below_anchor, parent))
        self.assertFalse(dependency(below_anchor, parent, anchor_clipped=True))
        for level in range(1, 5):
            for current in range(159, 169):
                call = Call('drain', level, current, 159)
                recurrence = max(ordinal_successor(exact_unbounded_rank(child, True))
                                 for child in drain_children(call, True))
                self.assertEqual(recurrence, exact_unbounded_rank(call, True))
            resolver = Call('resolve', level, 159)
            threshold = CantorPolynomial((10 ** 50, level - 1))
            child = cofinal_setup_child(resolver, threshold, True)
            self.assertGreaterEqual(child.current, 159)

    def test_strictly_increasing_caps_exact_against_successor_oracle(self):
        examples = ((lambda n: n, 4, 5),
                    (lambda n: n + 1, 3, 4),
                    (lambda n: 2 * n, 3, 3),
                    (lambda n: n * n, 2, 3))
        for cap, maximum_level, maximum_input in examples:
            oracle = finite_successor_oracle(cap)
            for level in range(maximum_level + 1):
                for n in range(1, maximum_input + 1):
                    resolver = Call('resolve', level, n)
                    self.assertEqual(oracle(resolver), exact_capped_rank(resolver, cap))
            for level in range(1, maximum_level + 2):
                for y in range(1, maximum_input + 1):
                    drain = Call('drain', level, y, 1000)
                    self.assertEqual(oracle(drain), exact_capped_rank(drain, cap))

    def test_quadratic_exact_ranks_and_attained_maximal_paths(self):
        cap = lambda n: n * n
        expected = ((1, 2, 5), (2, 2, 19), (3, 2, 261),
                    (1, 3, 10), (2, 3, 84), (3, 1, 6))
        for level, n, rank in expected:
            parent = Call('resolve', level, n)
            self.assertEqual(exact_capped_rank(parent, cap), rank)
            path = maximal_capped_path(parent, cap)
            self.assertEqual(len(path) - 1, rank)
            for before, after in zip(path, path[1:]):
                self.assertTrue(dependency(after, before, setup_cap=cap))
                self.assertEqual(exact_capped_rank(before, cap) - exact_capped_rank(after, cap), 1)
        # The carrier still includes drains above their anchor's setup cap.
        drain = Call('drain', 2, 100, 2)
        self.assertEqual(exact_capped_rank(drain, cap), 10002)
        self.assertFalse(dependency(drain, Call('resolve', 2, 2), setup_cap=cap))
        self.assertTrue(dependency(Call('resolve', 1, 100), drain, setup_cap=cap))

    def test_numeric_truncations_do_not_establish_transfinite_height(self):
        # Uniform cap M is not strictly increasing, so it is intentionally
        # checked separately from the iterated-cap theorem.
        for bound in range(1, 7):
            cap = lambda n, bound=bound: bound
            oracle = finite_successor_oracle(cap)
            for level in range(5):
                for n in range(1, bound + 1):
                    self.assertEqual(oracle(Call('resolve', level, n)), level * (bound + 1))
            for level in range(1, 5):
                for current in range(1, bound + 1):
                    self.assertEqual(oracle(Call('drain', level, current, 1)),
                                     (level - 1) * (bound + 1) + current)


if __name__ == '__main__':
    unittest.main()
