"""Guard, recursion, target, and uniform hierarchy-extension checks."""

import copy
import unittest

from collatz_ordinal.arithmetic.certificates import shortcut
from collatz_ordinal.switching_families.families import (
    maximal_odd_even_phase, select_certificate as cycle3_select,
)
from collatz_ordinal.transport.transport import contains
from .families import (
    SEEDS, check_recursive_family, nested_ladder_family, odd_ladder_family,
    recognize_nested_family, replay_family, replay_tail, reset_prefix,
    seed_ladder_family, select_family_certificate,
)


def direct(n, steps):
    bits = []
    for _ in range(steps):
        bits.append(str(n % 2))
        n = shortcut(n)
    return n, "".join(bits)


class RecursiveFamilyTests(unittest.TestCase):
    def test_odd_ladder_uniform_guards_and_original_target(self):
        for h in range(2, 65):
            instance = odd_ladder_family(h)
            certificate = instance.transport.certificate
            self.assertTrue(check_recursive_family(instance).accepted)
            self.assertEqual(certificate.steps, 5 * h + 1)
            self.assertEqual(certificate.odd_steps, 3 * h)
            self.assertEqual(certificate.offset, 27 ** h + 2 * 32 ** h - 3 * 18 ** h)
            for lift in range(3):
                n = certificate.least + lift * (1 << certificate.depth)
                phase = maximal_odd_even_phase(n)
                self.assertEqual((phase.odd_run, phase.even_run), (h, 1))
                self.assertGreater(phase.endpoint, n)
                replay = replay_family(instance, n)
                endpoint, word = direct(n, certificate.steps)
                self.assertEqual(endpoint, replay["endpoint"])
                self.assertEqual(word, certificate.word)
                self.assertLess(endpoint, n)

    def test_seed_ladders_recursive_parameter_and_actual_guards(self):
        for name, spec in SEEDS.items():
            for t in range(3, 41):
                instance = seed_ladder_family(name, t)
                certificate = instance.transport.certificate
                self.assertTrue(check_recursive_family(instance).accepted)
                for lift in range(2):
                    n = certificate.least + lift * (1 << certificate.depth)
                    replay = replay_family(instance, n)
                    tail = replay["tail"]
                    self.assertEqual(tail["initial_coefficient"] % 2, 1)
                    self.assertEqual([item["remaining"] for item in tail["sources"]], list(range(t, -1, -1)))
                    endpoint, word = direct(n, certificate.steps)
                    self.assertEqual((endpoint, word), (replay["endpoint"], certificate.word))
                    self.assertEqual(select_family_certificate(n).source, instance.family)
            base = seed_ladder_family(name, 3)
            self.assertTrue(contains(base.transport.certificate, spec.minimum_start))
            self.assertEqual(replay_family(base, spec.minimum_start)["endpoint"], spec.expected_endpoint)
        # For the159 ladder the full word forces both initial phases maximal.
        first = maximal_odd_even_phase(159)
        second = maximal_odd_even_phase(first.endpoint)
        self.assertEqual((first.odd_run, first.even_run, second.odd_run, second.even_run), (5, 1, 5, 3))

    def test_recursive_guards_and_tampering_rejected(self):
        good = seed_ladder_family("159", 4).as_dict()
        for field, value in [("repetitions", 2), ("repetitions", True)]:
            item = copy.deepcopy(good)
            item["parameters"][field] = value
            self.assertFalse(check_recursive_family(item).accepted)
        item = copy.deepcopy(good)
        item["transport"]["certificate"]["lower_bound"] = 2
        self.assertFalse(check_recursive_family(item).accepted)
        item = copy.deepcopy(good)
        item["transport"]["target"] = "latest_checkpoint"
        self.assertFalse(check_recursive_family(item).accepted)
        for entry, t, final in [(1, 1, True), (6, 1, False), (9, 1, True)]:
            with self.assertRaises(ValueError):
                replay_tail(entry, t, final)

    def test_unbounded_actual_tail_dependencies_and_old_gaps(self):
        for h in (6, 7, 16, 59, 60, 64, 80):
            instance = odd_ladder_family(h)
            n = instance.transport.certificate.least
            if h >= 59:
                self.assertEqual(cycle3_select(n).status, "coverage_gap")
            replay = replay_family(instance)
            checkpoints = [replay["entry"]] + [item["endpoint"] for item in replay["tail"]["sources"]]
            self.assertTrue(all(value > n for value in checkpoints[:h + 1]))
            self.assertLess(checkpoints[-1], n)

    def test_reset_prefix_uniform_identity_and_open_target(self):
        for j in range(1, 31):
            result = reset_prefix(j)
            endpoint, word = direct(result["start"], result["steps"])
            self.assertEqual((endpoint, word), (result["endpoint"], result["word"]))
            self.assertGreater(endpoint, result["start"])
            self.assertFalse(result["original_target_closed"])
        self.assertEqual(reset_prefix(1)["endpoint"], 91)
        self.assertEqual(reset_prefix(2)["endpoint"], 33215)
        self.assertEqual(select_family_certificate(159).source, "seed_ladder_159")
        self.assertEqual(select_family_certificate(1819).source, "seed_ladder_1819")
        self.assertEqual(select_family_certificate(116507).status, "coverage_gap")

    def test_nested_family_exact_minimum_tier_and_input_recognition(self):
        from collatz_ordinal.repeated_transfer.closure import resolve
        for t in range(5):
            instance = nested_ladder_family(t, 59)
            self.assertTrue(check_recursive_family(instance).accepted)
            for lift in range(2):
                n = instance.transport.certificate.least + lift * (1 << instance.transport.certificate.depth)
                recognized = recognize_nested_family(n)
                self.assertIsNotNone(recognized)
                self.assertEqual(recognized.parameters, instance.parameters)
                self.assertEqual(resolve(n, t).selection.status, "coverage_gap")
                resolved = resolve(n, t + 1)
                self.assertEqual(resolved.selection.status, "certified")
                self.assertTrue(instance.transport.certificate.word.startswith(resolved.certificate.word))
                self.assertLess(replay_family(instance, n)["endpoint"], n)
        with self.assertRaises(ValueError):
            nested_ladder_family(60, 59)


if __name__ == "__main__":
    unittest.main(verbosity=2)
