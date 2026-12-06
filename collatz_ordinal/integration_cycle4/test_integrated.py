import unittest

from collatz_ordinal.integration_cycle2.compressed import audit_run
from collatz_ordinal.repeated_transfer.closure import select_certificate


def selector(n):
    return select_certificate(n, level=3).certificate


class IntegratedRepeatedTests(unittest.TestCase):
    def test_newly_covered_starts_reach_one(self):
        for n in (159, 199, 231, 239, 303, 327, 359, 367,
                  411, 415, 423, 447, 1819):
            for strategy in ("leftmost", "rightmost"):
                result = audit_run(n, selector, strategy)
                self.assertEqual((result["status"], result["endpoint"]), ("reached_one", 1))
                self.assertTrue(result["trace"])
                for event in result["trace"]:
                    self.assertLess(event["natural_after"], event["natural_before"])

    def test_remaining_gaps_stay_visible(self):
        for n in (703, 927):
            for strategy in ("leftmost", "rightmost"):
                result = audit_run(n, selector, strategy)
                self.assertEqual((result["status"], result["endpoint"]), ("coverage_gap", n))
                self.assertEqual(result["trace"], [])


if __name__ == "__main__":
    unittest.main()
