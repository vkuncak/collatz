import unittest
from dataclasses import replace

from collatz_ordinal.arithmetic.certificates import check_certificate
from collatz_ordinal.repeated_transfer.closure import trace_to_target
from collatz_ordinal.switching_families.families import maximal_odd_even_phase
from .clipping import (check_even_clip, check_phase_clip, clip_even_run,
                       clip_odd_even_phase, original_phase_certificate)


def iterative_phase(n, target):
    value, odd_count, even_count = n, 0, 0
    while value % 2:
        value = (3 * value + 1) // 2
        odd_count += 1
    odd_endpoint = value
    first = None
    while value % 2 == 0:
        value //= 2
        even_count += 1
        if first is None and value < target:
            first = (odd_count + even_count, value)
    return odd_count, even_count, odd_endpoint, value, first


class PhaseClippingTests(unittest.TestCase):
    def test_closed_phase_matches_independent_iteration_all_small_targets(self):
        for n in range(3, 256, 2):
            for target in range(1, n + 1):
                result = clip_odd_even_phase(n, target)
                h, b, x, full, first = iterative_phase(n, target)
                self.assertTrue(check_phase_clip(result, target))
                self.assertEqual((result.odd_steps, result.even.maximal_even_steps,
                                  result.odd_endpoint, result.even.full_endpoint), (h, b, x, full))
                self.assertEqual(result.crossed, first is not None)
                self.assertEqual((result.used_steps, result.endpoint), first or (h + b, full))

    def test_even_threshold_matches_direct_run_for_all_small_targets(self):
        for x in range(2, 258, 2):
            for target in range(1, x + 1):
                result = clip_even_run(x, target)
                value, used, first = x, 0, None
                while value % 2 == 0:
                    value //= 2
                    used += 1
                    if first is None and value < target:
                        first = (used, value)
                self.assertTrue(check_even_clip(result, target))
                self.assertEqual((result.used_steps, result.endpoint), first or (used, value))
                self.assertEqual(result.crossed, first is not None)

    def test_strict_threshold_boundaries_and_unreachable_target_one(self):
        for target in (1, 2, 3, 17, 127):
            for j in range(1, 9):
                x = target << j
                result = clip_even_run(x, target)
                self.assertEqual(result.threshold_steps, j + 1)
                if target == 1:
                    self.assertFalse(result.crossed)
                elif target % 2 == 0:
                    self.assertTrue(result.crossed)
        result = clip_even_run(24, 7)
        self.assertEqual((result.threshold_steps, result.used_steps, result.endpoint), (2, 2, 6))
        result = clip_even_run(26, 7)
        self.assertFalse(result.crossed)
        self.assertEqual(result.endpoint, 13)

    def test_original_anchor_can_remain_open_after_local_descent(self):
        result = clip_odd_even_phase(15, 4)
        self.assertFalse(result.crossed)
        self.assertEqual(result.endpoint, 5)
        self.assertLess(result.endpoint, result.start)
        self.assertTrue(clip_odd_even_phase(15, 15).crossed)
        self.assertFalse(check_phase_clip(result, expected_target=15))

    def test_full_guard_depth_survives_clipping_and_class_lifts(self):
        result = clip_odd_even_phase(3)
        self.assertEqual((result.word, result.full_steps, result.guard_depth), ('1100', 5, 6))
        certificate = original_phase_certificate(3)
        self.assertEqual(certificate.depth, 6)
        self.assertTrue(check_certificate(certificate).accepted)
        for n in (3, 15, 23, 95, 159):
            result = clip_odd_even_phase(n)
            phase = maximal_odd_even_phase(n)
            endpoint, word = trace_to_target(n, phase.word, n)
            self.assertEqual((result.endpoint, result.word), (endpoint, word))
            certificate = original_phase_certificate(n)
            if certificate is not None:
                for lift in (0, 1, 7):
                    lifted = n + lift * (1 << certificate.depth)
                    full = maximal_odd_even_phase(lifted)
                    self.assertEqual((full.odd_run, full.even_run),
                                     (result.odd_steps, result.even.maximal_even_steps))
                    value = lifted
                    for bit in certificate.word:
                        self.assertEqual(value % 2, int(bit))
                        value = (3 * value + 1) // 2 if bit == '1' else value // 2
                    self.assertLess(value, lifted)
        self.assertIsNone(original_phase_certificate(7))

    def test_large_closed_inputs_need_no_linear_run_replay(self):
        target = 1 << 100000
        result = clip_even_run(3 * target, target)
        self.assertEqual((result.maximal_even_steps, result.used_steps), (100000, 2))
        self.assertTrue(check_even_clip(result))
        result = clip_odd_even_phase((1 << 4096) - 1)
        self.assertEqual(result.odd_steps, 4096)
        self.assertTrue(check_phase_clip(result))
        self.assertLess(result.endpoint, result.start ** 2)

    def test_malformed_records_and_changed_targets_are_rejected(self):
        result = clip_even_run(24, 7)
        for changed in (replace(result, endpoint=5), replace(result, used_steps=3),
                        replace(result, guard_depth=result.guard_depth - 1),
                        replace(result, maximal_even_steps=2), replace(result, crossed=False)):
            self.assertFalse(check_even_clip(changed))
        phase = clip_odd_even_phase(15)
        self.assertFalse(check_phase_clip(replace(phase, odd_steps=3)))
        self.assertFalse(check_phase_clip(replace(phase, target=7)))
        for start, target in ((1, 1), (2, 1), (3, 4), (True, 1), (3, 0)):
            with self.assertRaises(ValueError):
                clip_odd_even_phase(start, target)
        for start, target in ((3, 1), (2, 3), (0, 1), (4, True)):
            with self.assertRaises(ValueError):
                clip_even_run(start, target)


if __name__ == '__main__':
    unittest.main()
