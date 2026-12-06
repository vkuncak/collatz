import unittest
from unittest.mock import patch

from collatz_ordinal.bounded_call_ranks.ranks import (
    Call, RankExpression, RankTooLarge, actual_phase_setup,
    check_dependency, phase_quadratic_bound, rank, verify_integer_edge,
)
from collatz_ordinal.call_height.models import (
    dependency, exact_capped_rank, finite_successor_oracle, maximal_capped_path,
)
from collatz_ordinal.repeated_transfer.closure import trace_to_target
from collatz_ordinal.switching_families.families import maximal_odd_even_phase


class BoundedRankTests(unittest.TestCase):
    def test_all_four_edges_against_integer_values(self):
        edges = []
        for level in range(1, 5):
            for n in range(1, 7):
                edges.append((Call("resolve", level, n), Call("resolve", level - 1, n)))
                for y in range(1, n * n + 1):
                    edges.append((Call("resolve", level, n), Call("drain", level, y, n)))
            for anchor in (1, 20):
                for y in range(1, 8):
                    parent = Call("drain", level, y, anchor)
                    edges.append((parent, Call("resolve", level - 1, y)))
                    for z in range(1, y):
                        edges.append((parent, Call("drain", level, z, anchor)))
        self.assertEqual(len(edges), 612)
        for parent, child in edges:
            self.assertTrue(check_dependency(parent, child).accepted)
            self.assertTrue(dependency(child, parent, setup_cap=lambda n: n * n))
            self.assertTrue(verify_integer_edge(parent, child, "exact"))
            self.assertTrue(verify_integer_edge(parent, child, "upper"))

    def test_exactness_against_independent_successor_recursion(self):
        cap = lambda n: n * n
        oracle = finite_successor_oracle(cap)
        calls = [Call("resolve", level, n) for level in range(3) for n in range(1, 4)]
        calls += [Call("drain", level, y, 100) for level in range(1, 4) for y in range(1, 4)]
        calls += [Call("resolve", 3, 2)]
        for call in calls:
            exact = rank(call).materialize()
            self.assertEqual(exact, oracle(call))
            self.assertEqual(exact, exact_capped_rank(call, cap))
            path = maximal_capped_path(call, cap)
            self.assertEqual(len(path) - 1, exact)
            for parent, child in zip(path, path[1:]):
                checked = check_dependency(parent, child)
                self.assertTrue(checked.accepted)
                self.assertTrue(checked.proof.exact_drop_is_one)
                self.assertEqual(rank(parent).materialize() - rank(child).materialize(), 1)
        self.assertEqual(rank(Call("resolve", 3, 2)).materialize(), 261)

    def test_full_positive_carrier_is_not_anchor_clipped(self):
        edges = [
            (Call("resolve", 2, 100), Call("drain", 2, 1, 100)),
            (Call("drain", 3, 2, 1000), Call("resolve", 2, 2)),
            (Call("drain", 1, 3, 100), Call("drain", 1, 1, 100)),
        ]
        for parent, child in edges:
            self.assertTrue(check_dependency(parent, child).accepted)
            self.assertFalse(dependency(child, parent, setup_cap=lambda n: n * n, anchor_clipped=True))
        self.assertEqual(rank(Call("resolve", 0, 27)).materialize(), 0)
        self.assertEqual(rank(Call("resolve", 0, 27), "upper").materialize(), 54)

    def test_invalid_edges_returns_and_unbounded_setups_are_rejected(self):
        bad = [
            (Call("resolve", 0, 3), Call("drain", 1, 3, 3)),
            (Call("resolve", 2, 3), Call("resolve", 1, 4)),
            (Call("resolve", 2, 3), Call("drain", 2, 2, 4)),
            (Call("resolve", 1, 3), Call("drain", 1, 10, 3)),
            (Call("drain", 2, 5, 3), Call("resolve", 1, 4)),
            (Call("drain", 2, 5, 3), Call("drain", 2, 4, 2)),
            (Call("drain", 2, 5, 3), Call("drain", 2, 5, 3)),
            (Call("resolve", 1, 5), Call("drain", 2, 5, 3)),
        ]
        for parent, child in bad:
            self.assertFalse(check_dependency(parent, child).accepted)
        parent, child = Call("resolve", 1, 3), Call("drain", 1, 10, 3)
        self.assertTrue(dependency(child, parent))
        self.assertEqual(rank(parent).materialize(), rank(child).materialize())

    def test_symbolic_large_levels_do_not_expand_powers(self):
        level = 1_000_000
        edges = [
            (Call("resolve", level, 27), Call("resolve", level - 1, 27)),
            (Call("resolve", level, 27), Call("drain", level, 729, 27)),
            (Call("drain", level, 729, 27), Call("resolve", level - 1, 729)),
            (Call("drain", level, 729, 27), Call("drain", level, 728, 27)),
        ]
        with patch.object(RankExpression, "materialize", side_effect=AssertionError("must remain symbolic")):
            for parent, child in edges:
                self.assertTrue(check_dependency(parent, child).accepted)
                self.assertIn("2^", rank(parent).expression)
        with self.assertRaises(RankTooLarge):
            rank(edges[0][0]).materialize(4096)
        # Base one is exactly small even at a huge level; no power need be built.
        self.assertEqual(rank(Call("resolve", level, 1)).materialize(64), 2 * level)
        with self.assertRaises(RankTooLarge):
            rank(Call("resolve", level, 1), "upper").materialize(4096)
        # A large but materializable integer comparison is checked as well.
        parent, child = Call("resolve", 17, 27), Call("resolve", 16, 27)
        self.assertTrue(verify_integer_edge(parent, child, "exact"))

    def test_actual_phase_bound_including_clipped_even_checkpoints(self):
        starts = [3, 7, 15, 27, 31, 303, 1819, 305147]
        starts += [(1 << h) * a - 1 for h in range(1, 33) for a in (1, 3, 5)
                   if (1 << h) * a - 1 >= 3]
        starts += [(1 << h) - 1 for h in (64, 127, 256)]
        for n in starts:
            proof = phase_quadratic_bound(n)
            self.assertTrue(all(proof["facts"].values()))
            phase = maximal_odd_even_phase(n)
            clipped, word = trace_to_target(n, phase.word, n)
            self.assertEqual(clipped, proof["clipped_setup_checkpoint"])
            self.assertEqual(len(word), proof["clipped_prefix_steps"])
            self.assertTrue(actual_phase_setup(3, n)["edge_check"]["accepted"])
        self.assertEqual((phase_quadratic_bound(3)["endpoint"],
                          phase_quadratic_bound(3)["clipped_setup_checkpoint"]), (1, 2))
        self.assertEqual((phase_quadratic_bound(15)["endpoint"],
                          phase_quadratic_bound(15)["clipped_setup_checkpoint"]), (5, 10))
        for n in (0, 1, 2, 4):
            with self.assertRaises(ValueError):
                phase_quadratic_bound(n)


if __name__ == "__main__":
    unittest.main()
