import unittest

from collatz_ordinal.integration_cycle2.compressed import audit_run
from collatz_ordinal.switching_families.families import select_certificate


def selector(n):
    return select_certificate(n, fallback_steps=0).certificate


class IntegratedSwitchTests(unittest.TestCase):
    def test_previous_gaps_reach_one_under_both_schedules(self):
        for n in (31, 39, 47, 59, 63, 71, 79, 91, 95):
            for strategy in ("leftmost", "rightmost"):
                result = audit_run(n, selector, strategy)
                self.assertEqual((result["status"], result["endpoint"]), ("reached_one", 1))
                self.assertTrue(result["trace"])
                for event in result["trace"]:
                    self.assertLess(event["natural_after"], event["natural_before"])

    def test_uncovered_inputs_remain_explicit(self):
        for n in (159, 1819):
            for strategy in ("leftmost", "rightmost"):
                result = audit_run(n, selector, strategy)
                self.assertEqual((result["status"], result["endpoint"]), ("coverage_gap", n))
                self.assertEqual(result["trace"], [])


if __name__ == "__main__":
    unittest.main()
