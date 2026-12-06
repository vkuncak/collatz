import itertools
import unittest
from .certificate import (
    check_natural_rule, check_ordinal_rule, check_semantics,
    check_no_lhs_overlap, natural_delta,
)
from .rules import (
    ALPHABET, DIGITS, ADMIN_RULES, TEN_RULES, FULL_RULES, ODD_RULE,
    counts, decode, encode_binary, shortcut, rewrites, natural_potential,
    normalize_admin, admin_potential, exact_ten_rank, odd_rank_increase, v2,
)


def words(alphabet, maximum):
    for length in range(maximum + 1):
        for symbols in itertools.product(alphabet, repeat=length):
            yield "".join(symbols)


class RewritingTests(unittest.TestCase):
    def test_symbolic_certificates_and_negative_control(self):
        for rule in TEN_RULES:
            self.assertTrue(check_natural_rule(rule)["accepted"])
            self.assertTrue(check_ordinal_rule(rule)["accepted"])
        self.assertFalse(check_natural_rule(ODD_RULE)["accepted"])
        self.assertFalse(check_ordinal_rule(ODD_RULE)["accepted"])
        # The natural template needs c>=2 when its quadratic coefficient is 1.
        self.assertFalse(all(check_natural_rule(r, 1, 1)["accepted"] for r in TEN_RULES))
        self.assertTrue(all(check_natural_rule(r, 1, 2)["accepted"] for r in TEN_RULES))
        # No linear template c*d+i+b can cover the unbounded suffix contexts.
        for coefficient in range(20):
            self.assertFalse(all(check_natural_rule(r, 0, coefficient)["accepted"] for r in TEN_RULES))

    def test_symbolic_deltas_in_arbitrary_contexts(self):
        contexts = tuple(words(ALPHABET, 2))
        for rule in FULL_RULES:
            delta = natural_delta(rule)
            for prefix in contexts:
                dp, _, bp = counts(prefix)
                for suffix in contexts:
                    ds, _, _ = counts(suffix)
                    before, after = prefix + rule.lhs + suffix, prefix + rule.rhs + suffix
                    self.assertEqual(natural_potential(after) - natural_potential(before),
                                     delta.evaluate(Dp=dp, Ds=ds, Bp=bp))

    def test_all_rule_semantics(self):
        self.assertTrue(all(check_semantics(r)["accepted"] for r in FULL_RULES))
        for interior in words(DIGITS, 4):
            word = "L" + interior + "R"
            n = decode(word)
            for step in rewrites(word):
                expected = n if step.rule.kind == "administrative" else shortcut(n)
                self.assertEqual(decode(step.after), expected)
                if step.rule in TEN_RULES:
                    self.assertEqual(exact_ten_rank(step.after), exact_ten_rank(word) - 1)
                else:
                    self.assertEqual(exact_ten_rank(step.after) - exact_ten_rank(word), odd_rank_increase(n))
                if step.rule.kind == "administrative":
                    self.assertEqual(admin_potential(step.after), admin_potential(word) - 1)

    def test_normalization_exact_cost_and_bound(self):
        for interior in words(DIGITS, 5):
            word = "L" + interior + "R"
            d, i, b = counts(word)
            left, left_trace = normalize_admin(word)
            right, right_trace = normalize_admin(word, "rightmost")
            self.assertEqual(left, encode_binary(decode(word)))
            self.assertEqual(left, right)
            self.assertEqual(len(left_trace), len(right_trace))
            self.assertEqual(len(left_trace), admin_potential(word))
            self.assertLessEqual(len(left_trace), i + d * d)
            self.assertGreaterEqual(len(left_trace), i + d * (d + 1) // 2)

    def test_collision_and_stop_at_one(self):
        self.assertEqual(counts("L0R"), counts("L2R"))
        self.assertEqual([decode(w) for w in ("L0R", "LtR", "L2R")], [3, 3, 5])
        stronger = ("LttfR", "LttR", "Lt2R", "L2tR", "LfttR")
        self.assertEqual([decode(w) for w in stronger], [14, 7, 11, 11, 11])
        for before, after in zip(stronger, stronger[1:]):
            self.assertIn(after, [step.after for step in rewrites(before)])
        self.assertEqual(sorted(stronger[0]), sorted(stronger[-1]))
        self.assertEqual(counts(stronger[0]).i, counts(stronger[-1]).i)
        self.assertEqual(rewrites("LR"), ())
        self.assertEqual(decode("LR"), 1)
        self.assertEqual(encode_binary(1), "LR")
        for invalid in ("", "R", "LLR", "LfRL", "LxR"):
            with self.assertRaises(ValueError):
                decode(invalid)

    def test_diamond_by_disjoint_redexes(self):
        self.assertTrue(check_no_lhs_overlap()["accepted"])
        for word in words(ALPHABET, 5):
            steps = rewrites(word)
            for first, second in itertools.combinations(steps, 2):
                self.assertGreaterEqual(abs(first.position - second.position), 2)
                left_targets = {r.after for r in rewrites(first.after)}
                right_targets = {r.after for r in rewrites(second.after)}
                self.assertTrue(left_targets & right_targets)

    def test_long_carry_and_large_contexts(self):
        for size in (1, 8, 32, 128):
            word = "L" + "t" * size + "2" * size + "R"
            n = decode(word)
            result, trace = normalize_admin(word)
            self.assertEqual(result, encode_binary(n))
            self.assertEqual(len(trace), admin_potential(word))
            self.assertLessEqual(len(trace), size * (2 * size))
            for step in trace:
                self.assertEqual(exact_ten_rank(step.after), exact_ten_rank(step.before) - 1)


if __name__ == "__main__":
    unittest.main()
