import unittest

from collatz_ordinal.arithmetic.certificates import (
    certify_input, make_certificate, select_known_certificate,
)
from collatz_ordinal.integration.checkpoint import State, advance, renew, run, start, validate
from collatz_ordinal.rewriting.rules import rewrites, encode_binary, decode


class CheckpointTests(unittest.TestCase):
    def test_partial_selector_exposes_gap(self):
        for n in (7, 27):
            result = run(n)
            self.assertEqual(result["status"], "coverage_gap")
            self.assertEqual(result["endpoint"], n)
        for n in (1, 2, 3, 15, 23, 95):
            self.assertIn(run(n)["status"], ("reached_one", "coverage_gap"))

    def test_independent_schedules_and_mixed_words(self):
        # Compare distinct rewrite schedules and nonbinary encodings with
        # bounded witness certificates. Every step is checked for semantic
        # validity and strict ordinal descent by advance/renew.
        selector = lambda n: certify_input(n, 1000)
        for word in ("L0R", "Lf1R", "Lt2R", "L120R", "L22R"):
            n = decode(word)
            left = run(n, selector, "leftmost", initial_word=word)
            right = run(n, selector, "rightmost", initial_word=word)
            self.assertEqual(left["status"], "reached_one")
            self.assertEqual(right["status"], "reached_one")
            self.assertEqual(len(left["trace"]), len(right["trace"]))

    def test_27_and_original_anchor(self):
        result = run(27, selector=lambda n: certify_input(n, 1000))
        self.assertEqual(result["status"], "reached_one")
        self.assertTrue(any(x["decoded_after"] > x["decoded_before"] for x in result["trace"]))
        renewals = [x for x in result["trace"] if x["rule"] == "certificate renewal"]
        self.assertTrue(renewals)
        for event in renewals:
            self.assertLess(event["coefficients_after"][2], event["coefficients_before"][2])

    def test_invalid_certificates_and_state_rejected(self):
        with self.assertRaises(ValueError):
            start(encode_binary(3), make_certificate(2, 1, "10"))
        with self.assertRaises(ValueError):
            start(encode_binary(5), make_certificate(2, 1, "10", lower_bound=10))
        cert = select_known_certificate(3)
        initial = start(encode_binary(3), cert)
        with self.assertRaises(ValueError):
            renew(initial, cert)
        with self.assertRaises(ValueError):
            validate(State(3, cert.steps, encode_binary(5), cert))
        state = initial
        while state.remaining:
            state = advance(state, rewrites(state.word)[0])
        with self.assertRaises(ValueError):
            advance(state, [r for r in rewrites(state.word) if r.rule.kind != "administrative"][0])


if __name__ == "__main__":
    unittest.main()
