"""Regression checks against direct orbit arithmetic and independent enumeration."""

import itertools
import unittest
from dataclasses import replace

from certificates import (
    affine_word, certify_input, check_certificate, enumerate_prefix_certificates,
    first_descent, make_certificate, odd_run_family, select_known_certificate, shortcut,
)


class CertificateTests(unittest.TestCase):
    def test_required_positive_controls(self):
        for residue, depth, word in [(0, 1, "0"), (1, 2, "10"), (3, 4, "1100")]:
            self.assertTrue(check_certificate(make_certificate(depth, residue, word)).accepted)

    def test_strict_endpoint_and_malformed_certificates(self):
        good = make_certificate(2, 1, "10")
        bad_cases = [
            make_certificate(2, 1, "10", lower_bound=1),
            replace(good, least=9),
            replace(good, residue=0),
            replace(good, steps=1),
            replace(good, depth=1),
            replace(good, offset=0),
            replace(good, odd_steps=0),
            replace(good, lower_bound=0),
            replace(good, word="1x"),
            replace(good, residue=-3),
            replace(good, depth=True),
            make_certificate(1, 1, "1"),
            {},
            {**good.as_dict(), "unrecognized": 1},
        ]
        for bad in bad_cases:
            with self.subTest(certificate=bad):
                self.assertFalse(check_certificate(bad).accepted)
        self.assertEqual(check_certificate(bad_cases[0]).margin, 0)

    def test_parity_residue_bijection_and_affine_identity(self):
        # Independent direct iteration, including four lifts of each residue.
        for k in range(1, 11):
            residues = set()
            for bits in itertools.product("01", repeat=k):
                word = "".join(bits)
                affine = affine_word(word)
                residues.add(affine.residue)
                for lift in range(1, 5):
                    start = affine.residue + lift * (1 << k)
                    current = start
                    observed = ""
                    for _ in range(k):
                        observed += str(current % 2)
                        current = shortcut(current)
                    self.assertEqual(observed, word)
                    self.assertEqual((1 << k) * current, 3 ** affine.odd_steps * start + affine.offset)
            self.assertEqual(residues, set(range(1 << k)))

    def test_individual_witness_certificate(self):
        for n in range(2, 5001):
            certificate = certify_input(n, 2000)
            self.assertIsNotNone(certificate)
            self.assertEqual(certificate.least, n)
            self.assertTrue(check_certificate(certificate).accepted)
            current = n
            for _ in range(certificate.steps):
                current = shortcut(current)
            self.assertLess(current, n)
        # The bound is explicit; exhaustion never produces a certificate.
        self.assertIsNone(certify_input(27, 1))

    def test_arbitrarily_long_odd_family(self):
        for h in range(2, 101):
            q, r, certificate = odd_run_family(h)
            self.assertLessEqual(q, h)
            self.assertEqual((3 ** h * r) % (1 << q), 1)
            self.assertEqual(certificate.offset, 3 ** h - (1 << h))
            self.assertTrue(check_certificate(certificate).accepted)
            for t in range(4):
                n = certificate.residue + t * (1 << certificate.depth)
                current = n
                observed = ""
                for _ in range(certificate.steps):
                    observed += str(current % 2)
                    current = shortcut(current)
                self.assertEqual(observed, certificate.word)
                self.assertLess(current, n)

    def test_total_selector_exposes_coverage_gap(self):
        self.assertIsNone(select_known_certificate(1))
        self.assertIsNone(select_known_certificate(7))
        self.assertIsNone(select_known_certificate(27))
        for n in [2, 3, 5, 15, 23, 95, 383, 575]:
            certificate = select_known_certificate(n)
            self.assertIsNotNone(certificate)
            self.assertTrue(check_certificate(certificate).accepted)
            self.assertEqual(n % (1 << certificate.depth), certificate.residue)

    def test_unbounded_depth_obstruction(self):
        for h in range(2, 257):
            n = (1 << h) - 1
            current = n
            for j in range(h + 1):
                self.assertEqual(current, 3 ** j * (1 << (h - j)) - 1)
                self.assertGreaterEqual(current, n)
                if j < h:
                    self.assertEqual(current % 2, 1)
                    current = shortcut(current)

    def test_prefix_cover_matches_independent_input_checks(self):
        depth = 10
        result = enumerate_prefix_certificates(depth)
        # At final depth, an earlier prefix can close iff the least input
        # in that full-depth cylinder has a direct descent by that depth.
        independently_unresolved = 0
        modulus = 1 << depth
        for residue in range(modulus):
            least = residue if residue >= 2 else residue + modulus
            if first_descent(least, depth) is None:
                independently_unresolved += 1
        self.assertEqual(result["levels"][-1]["unresolved_cylinders"], independently_unresolved)
        self.assertTrue(result["all_odd_cylinder_unresolved"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
