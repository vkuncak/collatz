from copy import deepcopy
from fractions import Fraction
import unittest

from collatz_ordinal.adaptive_families.families import (
    check_adaptive_family, phase_cost, phase_ladder_family, recommended_tail,
    repeated_phase_family, repeated_three_density, replay_family,
    reset_obstruction,
)
from collatz_ordinal.arithmetic.certificates import shortcut
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import check_transport, make_transport


class AdaptiveFamilyTests(unittest.TestCase):
    def test_uniform_variable_phases_and_independent_orbit_replay(self):
        phase_lists = [(), (3,), (2, 3), (3, 2), (2, 5, 2), (5, 3, 2),
                       (7, 4), (60, 2), (2, 11, 3, 8), tuple(range(2, 12))]
        for phases in phase_lists:
            family = phase_ladder_family(phases, recommended_tail(phases))
            self.assertTrue(check_adaptive_family(family).accepted)
            cert = family.transport.certificate
            for lift in range(2):
                start = cert.least + (lift << cert.depth)
                replay = replay_family(family, start)
                current = start
                for bit in cert.word:
                    self.assertEqual(current % 2, int(bit))
                    current = shortcut(current)
                self.assertEqual(current, replay["endpoint"])
                self.assertLess(current, start)
                self.assertGreater(start + 5, 2 * 9 ** family.h)
                self.assertLess(len(phases) + 1, start.bit_length())
                self.assertLess(family.budget, 1)

    def test_exact_tiers_beyond_repeated_110(self):
        for phases in [(3,), (2, 3), (3, 2), (2, 5, 2), (5, 3, 2), (7, 4), (60, 2)]:
            family = phase_ladder_family(phases, recommended_tail(phases))
            cert = family.transport.certificate
            for lift in range(2):
                start = cert.least + (lift << cert.depth)
                self.assertEqual(resolve(start, len(phases)).selection.status, "coverage_gap")
                success = resolve(start, len(phases) + 1)
                self.assertEqual(success.selection.status, "certified")
                self.assertTrue(cert.word.startswith(success.certificate.word))

    def test_exact_budget_and_independent_symbolic_cost_bound(self):
        self.assertEqual([phase_cost(a) for a in range(2, 7)], [1, 4, 6, 8, 11])
        for a in range(2, 101):
            cost = phase_cost(a)
            self.assertLessEqual(cost, 3 * a)
            lam = Fraction(3 ** a, 1 << (a + 1))
            self.assertLess(lam * Fraction(27, 32) ** cost, 1)
            self.assertGreaterEqual(lam * Fraction(27, 32) ** (cost - 1), 1)
        # The exact budget is strictly more permissive than summing individual costs.
        self.assertEqual(recommended_tail((3,) * 19), 76)
        self.assertTrue(check_adaptive_family(repeated_phase_family(3, 19, 59)).accepted)
        with self.assertRaises(ValueError):
            repeated_phase_family(3, 20, 59)
        self.assertTrue(check_adaptive_family(repeated_phase_family(2, 80, 59)).accepted)

    def test_guard_target_and_tier_tampering_rejected(self):
        family = phase_ladder_family((2, 5, 3), 59)
        cases = []
        for key, value in [("h", 58), ("successful_level", 3),
                           ("phase_lengths", [2, 1, 3]),
                           ("phase_lengths", [2, True, 3])]:
            item = deepcopy(family.as_dict())
            item["parameters"][key] = value
            cases.append(item)
        item = deepcopy(family.as_dict())
        item["transport"]["target"] = "latest_checkpoint"
        cases.append(item)
        item = deepcopy(family.as_dict())
        item["transport"]["certificate"]["lower_bound"] = 1
        cases.append(item)
        for item in cases:
            self.assertFalse(check_adaptive_family(item).accepted)
        for phases, h in [([1], 59), ([True], 59), ([3], 58), ([3] * 20, 59)]:
            with self.assertRaises(ValueError):
                phase_ladder_family(phases, h)
        with self.assertRaises(ValueError):
            replay_family(family, family.transport.certificate.least + 2)
        # A genuine source descent may still leave the original target open.
        replay = replay_family(family)
        first_tail = replay["tail"]["sources"][0]
        self.assertLess(first_tail["endpoint"], first_tail["start"])
        self.assertGreater(first_tail["endpoint"], replay["original_target"])
        words = tuple("1" * a + "0" for a in family.phase_lengths + (family.h,)) + ("10",)
        bad = make_transport(max(sum(map(len, words)), replay["original_target"].bit_length()),
                             replay["original_target"], words)
        self.assertFalse(check_transport(bad).accepted)

    def test_entire_reset_index_family_has_the_proved_obstruction(self):
        for j in list(range(1, 41)) + [100, 1000]:
            obstruction = reset_obstruction(j)
            self.assertEqual(obstruction["family_status"], "coverage_gap")
            self.assertEqual(obstruction["phase_lengths_before_one_run"], [2, 6 * j - 1])
            self.assertEqual(obstruction["next_odd_run"], 1)
            self.assertLess(obstruction["actual_tail_valuation"], obstruction["required_tail_valuation"])

    def test_density_of_disjoint_repeated_three_subfamily(self):
        # Sum the h-tail exactly, then a long finite t-prefix independently.
        partial = sum((Fraction(1, 1 << (4 * t + 5 * max(59, 4 * t) + 1))
                       * Fraction(32, 31) for t in range(1, 31)), Fraction())
        exact = repeated_three_density()
        self.assertGreater(exact, partial)
        remainder = Fraction(1, 1 << (24 * 31 + 1)) * Fraction(32, 31) / (1 - Fraction(1, 1 << 24))
        self.assertEqual(exact - partial, remainder)
        self.assertGreater(exact, 0)


if __name__ == "__main__":
    unittest.main()
