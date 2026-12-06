"""Tests target phase changes, independent costs, and honest failure statuses."""
import unittest

from collatz_ordinal.arithmetic.certificates import certify_input, make_certificate, select_known_certificate
from collatz_ordinal.integration.checkpoint import advance, start
from collatz_ordinal.rewriting.rules import (
    canonical_block, decode, encode_binary, normalize_admin, rewrites,
)
from collatz_ordinal.transport.transport import select_certificate
from .compressed import NaturalRanker, audit_run, bounded_suffix_cost, work


class CompressedTests(unittest.TestCase):
    def test_cost_against_independent_rewrite_schedule(self):
        for n in range(1, 80):
            for k in (0, 1, 2, 7, 20):
                word, count = encode_binary(n), 0
                for _ in range(k):
                    if decode(word) == 1:
                        break
                    word, trace = canonical_block(word)
                    count += len(trace)
                word, trace = normalize_admin(word)
                count += len(trace)
                self.assertEqual(count, bounded_suffix_cost(n, k))

    def test_exact_decrease_for_different_schedules(self):
        selector = lambda n: certify_input(n, 1000)
        for word in ("L0R", "Lf1R", "Lt2R", "L120R", "L22R"):
            for strategy in ("leftmost", "rightmost"):
                result = audit_run(decode(word), selector, strategy, word)
                self.assertEqual(result["status"], "reached_one")
                for event in result["trace"]:
                    self.assertLess(event["natural_after"], event["natural_before"])
                    if event["rule"] != "certificate renewal":
                        self.assertEqual(event["work_before"] - event["work_after"], 1)

    def test_early_one_and_end_budget(self):
        # This accepted certificate has a formal unrestricted suffix after 1.
        certificate = make_certificate(3, 2, "010")
        state = start(encode_binary(2), certificate)
        after = advance(state, rewrites(state.word)[0])
        self.assertEqual(after.remaining, 2)
        self.assertEqual(work(state), 1)
        self.assertEqual(work(after), 0)
        result = audit_run(2, lambda n: certificate)
        self.assertEqual(result["status"], "reached_one")
        self.assertEqual(len(result["trace"]), 1)

    def test_coverage_gap_is_not_success(self):
        for n in (7, 27):
            result = audit_run(n)
            self.assertEqual((result["status"], result["endpoint"]), ("coverage_gap", n))
        result = audit_run(95)
        self.assertEqual((result["status"], result["endpoint"]), ("coverage_gap", 91))
        self.assertEqual(audit_run(3, max_events=0)["status"], "event_limit")
        extended = lambda n: select_certificate(n, fallback_steps=0).certificate
        for strategy in ("leftmost", "rightmost"):
            for n in (7, 27):
                result = audit_run(n, extended, strategy)
                self.assertEqual((result["status"], result["endpoint"]), ("reached_one", 1))
            for n, endpoint in ((31, 31), (95, 91)):
                result = audit_run(n, extended, strategy)
                self.assertEqual((result["status"], result["endpoint"]), ("coverage_gap", endpoint))

    def test_natural_ranker_requires_fixed_valid_selector(self):
        bounded_suffix_cost(2, 1)  # Cached values must not bypass type validation.
        with self.assertRaises(ValueError):
            bounded_suffix_cost(2, True)
        ranker = NaturalRanker()
        ranker.budget(2)
        for bad in (True, 2.0, 1, -2):
            with self.assertRaises(ValueError):
                ranker.budget(bad)
        for n in range(2, 40):
            self.assertEqual(ranker.base(n + 1) - ranker.base(n), ranker.budget(n) + 1)
        alternative = make_certificate(3, 3, "1100")  # invalid depth: k>ell
        with self.assertRaises(ValueError):
            NaturalRanker(lambda n: alternative).certificate(3)
        with self.assertRaises(ValueError):
            NaturalRanker(lambda n: select_known_certificate(5)).certificate(3)
        state = start(encode_binary(3), make_certificate(5, 3, "1100"))
        with self.assertRaises(ValueError):
            ranker.rank(state)


if __name__ == "__main__":
    unittest.main()
