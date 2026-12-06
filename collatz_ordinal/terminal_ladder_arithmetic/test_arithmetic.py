from dataclasses import replace
from math import comb
import unittest

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.arithmetic.certificates import check_certificate, shortcut
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_dependencies.parser import recognize as old_recognize
from collatz_ordinal.terminal_ladders.parser import recognize
from collatz_ordinal.terminal_ladders.program import make_family
from collatz_ordinal.terminal_ladder_arithmetic.arithmetic import (
    flat_family, least_member_outside_tier, parameter_lists, replay_family,
    reset_obstruction,
)


EXAMPLES = [((), 3, 4), ((), 4, 4), ((2,), 4, 4), ((3,), 3, 4),
            ((2, 2, 2), 4, 5), ((2, 2, 2, 2), 3, 4), ((2, 3), 5, 8)]


class TerminalArithmeticTests(unittest.TestCase):
    def test_independent_flat_and_compressed_certificates_agree(self):
        for phases, h, q in EXAMPLES:
            flat = flat_family(phases, h, q)
            compressed = make_family(phases, h, q)
            self.assertEqual(materialize(compressed.program), flat.certificate)
            cert = flat.certificate
            delta = (1 << cert.steps) - 3 ** cert.odd_steps
            cutoff = cert.offset // delta + 1
            self.assertEqual(cert.lower_bound, max(2, cutoff))
            self.assertGreater(delta * cert.lower_bound - cert.offset, 0)
            self.assertLessEqual(delta * (cutoff - 1) - cert.offset, 0)
            altered = replace(cert, offset=cert.offset + 1)
            self.assertFalse(check_certificate(altered).accepted)

    def test_actual_guards_full_replay_and_input_derived_bounds(self):
        for phases, h, q in EXAMPLES:
            family = flat_family(phases, h, q)
            cert = family.certificate
            for lift in range(2):
                n = cert.least + (lift << cert.depth)
                replay = replay_family(family, n)
                x = n
                for bit in cert.word:
                    self.assertEqual(x % 2, int(bit))
                    x = shortcut(x)
                self.assertEqual(x, replay["endpoint"])
                self.assertLess(x, n)
                self.assertGreater(n, 3 ** q)
                self.assertLess(2 * family.phase_bits, 15 * q)
                self.assertLess(cert.steps, 6 * n.bit_length())
                self.assertLess(family.phase_bits, 5 * n.bit_length())
                self.assertLessEqual(replay["maximal_tail_endpoint"], replay["endpoint"])

    def test_maximal_tail_parser_and_exact_frozen_tier(self):
        for phases, h, q in EXAMPLES:
            family = flat_family(phases, h, q)
            n = family.certificate.least
            replay = replay_family(family)
            result = recognize(n)
            self.assertTrue(result.accepted)
            self.assertEqual(result.phase_lengths, phases)
            self.assertEqual(result.final_odd_run, h)
            self.assertEqual(result.tail_pairs, replay["maximal_tail_pairs"])
            self.assertEqual(result.successful_level, len(phases) + 1)
            self.assertEqual(resolve(n, len(phases)).selection.status, "coverage_gap")
            success = resolve(n, len(phases) + 1)
            self.assertEqual(success.selection.status, "certified")
            self.assertTrue(family.certificate.word.startswith(success.certificate.word))

    def test_parameter_enumeration_against_ordered_composition_counts(self):
        expected = [3, 14, 40, 105, 295, 755, 1855, 4515]
        for q, count in zip(range(4, 12), expected):
            self.assertEqual(sum(1 for _ in parameter_lists(q, 3)), count)
        # Independently recompute the first four counts without traversing lists.
        for q, count in zip(range(4, 8), expected):
            bound = (15 * q - 1) // 2
            total_count = 0
            for h in range(3, bound):
                for t in range(3, bound // 3 + 1):
                    for odd_sum in range(2 * t, bound - t - h):
                        if 3 ** (odd_sum + h + q) < 1 << (odd_sum + t + h + 1 + 2 * q):
                            total_count += comb(odd_sum - t - 1, t - 1)
            self.assertEqual(total_count, count)

    def test_global_grammar_minima_and_new_public_acceptance(self):
        total = least_member_outside_tier(0)
        self.assertEqual((total["least_input"], total["h"], total["q"]), (303, 4, 4))
        minimum = least_member_outside_tier(3)
        self.assertEqual(minimum["least_input"], 305147)
        self.assertEqual((minimum["phase_lengths"], minimum["h"], minimum["q"]), ([2, 2, 2], 4, 5))
        self.assertEqual(minimum["candidate_families_checked"], 7582)
        self.assertEqual(minimum["first_excluded_q"], 12)
        self.assertGreaterEqual(minimum["excluded_q_input_lower_bound"], minimum["least_input"])
        self.assertFalse(old_recognize(minimum["least_input"]).accepted)
        self.assertEqual(resolve(minimum["least_input"], 3).selection.status, "coverage_gap")
        self.assertEqual(resolve(minimum["least_input"], 4).selection.status, "certified")

    def test_fresh_reset_obstruction_for_arbitrarily_long_admissible_tails(self):
        for j in list(range(1, 21)) + [43, 107, 171, 683]:
            item = reset_obstruction(j)
            n, z = item["original_start"], item["maximal_tail_endpoint"]
            self.assertGreater(z, n)
            self.assertLessEqual(item["maximal_tail_pairs"], 2 * j)
            self.assertGreater(9 * 16 ** j * z, 6561 ** j)
            self.assertGreater(6561 ** j, 4 * 1024 ** j)
            self.assertFalse(recognize(n).accepted)
        # These examples already satisfy the new minimum q; the failure is target closure.
        for j, q in [(43, 4), (171, 5), (683, 6)]:
            self.assertEqual(reset_obstruction(j)["maximal_tail_pairs"], q)

    def test_original_target_is_not_a_local_source_target(self):
        family = flat_family((2, 2, 2), 4, 5)
        replay = replay_family(family)
        start = replay["original_target"]
        self.assertEqual(start, 305147)
        self.assertTrue(all(source["endpoint"] < source["start"] for source in replay["tail"]["sources"]))
        self.assertTrue(all(source["endpoint"] > start for source in replay["tail"]["sources"][:-1]))
        self.assertEqual(replay["endpoint"], 260983)
        with self.assertRaises(ValueError):
            flat_family((2, 2, 2), 4, 4)
        with self.assertRaises(ValueError):
            replay_family(family, start + 2)


if __name__ == "__main__":
    unittest.main()
