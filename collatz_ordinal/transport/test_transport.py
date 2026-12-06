"""Independent arithmetic and target-retention checks for cycle 2."""

import itertools
import unittest

from collatz_ordinal.arithmetic.certificates import (
    affine_word, check_certificate, make_certificate, select_known_certificate, shortcut,
)
from .transport import (
    PUMP, SEED_TAIL, append_even_extension, check_transport, contains,
    make_transport, odd_even_odd_family, pumped_seed_family, select_certificate,
    valuation_two,
)


def direct(n, steps):
    word = []
    for _ in range(steps):
        word.append(str(n % 2))
        n = shortcut(n)
    return n, "".join(word)


class TransportTests(unittest.TestCase):
    def test_original_target_is_not_intermediate_target(self):
        # 7 -> C^4=13; the two-step downstream certificate proves 10<13,
        # but does not prove 10<7.
        self.assertEqual(direct(7, 4)[0], 13)
        downstream = make_certificate(2, 1, "10")
        self.assertTrue(check_certificate(downstream).accepted)
        self.assertTrue(contains(downstream, 13))
        wrong = make_transport(6, 7, ("1110", "10"))
        self.assertFalse(check_transport(wrong).accepted)
        self.assertEqual(direct(7, 6)[0], 10)
        right = make_transport(7, 7, ("1110", "10", "0"))
        self.assertTrue(check_transport(right).accepted)
        self.assertEqual(direct(7, 7)[0], 5)

    def test_contracting_slope_with_growing_endpoint(self):
        # 7 -> ... -> 5 -> 8, with slope 243/256 but endpoint above 7.
        certificate = make_transport(8, 7, ("1110100", "1"))
        result = check_transport(certificate)
        self.assertFalse(result.accepted)
        self.assertEqual(result.multiplier, 243)
        self.assertEqual(result.offset, 347)
        self.assertEqual(result.original_target_margin, -256)
        self.assertEqual(direct(7, 8)[0], 8)

    def test_tampering_and_wrong_target_are_rejected(self):
        good = odd_even_odd_family(3).transport.as_dict()
        self.assertTrue(check_transport(good).accepted)
        mutations = []
        import copy
        for field, value in [("steps", 4), ("odd_steps", 1), ("offset", 0), ("word", "1111")]:
            item = copy.deepcopy(good)
            item["blocks"][0][field] = value
            mutations.append(item)
        item = copy.deepcopy(good)
        item["target"] = "last_intermediate_value"
        mutations.append(item)
        item = copy.deepcopy(good)
        item["certificate"]["offset"] += 1
        mutations.append(item)
        for item in mutations:
            self.assertFalse(check_transport(item).accepted)

    def test_even_extension_bound_and_prefix_inclusion(self):
        for length in range(1, 9):
            for bits in itertools.product("01", repeat=length):
                prefix = "".join(bits)
                q, certificate = append_even_extension(prefix)
                self.assertLessEqual(q, length + 1)
                self.assertTrue(check_certificate(certificate).accepted)
                self.assertEqual(certificate.residue % (1 << length), affine_word(prefix).residue)
                endpoint, word = direct(certificate.least, certificate.steps)
                self.assertEqual(word, certificate.word)
                self.assertLess(endpoint, certificate.least)

    def test_new_uniform_family_and_disjointness(self):
        for h in range(2, 101):
            family = odd_even_odd_family(h)
            q = family.parameters["q"]
            certificate = family.transport.certificate
            self.assertLessEqual(q, h)
            self.assertTrue(check_transport(family.transport).accepted)
            for lift in range(4):
                n = certificate.residue + lift * (1 << certificate.depth)
                self.assertEqual(valuation_two(n + 1), h)
                self.assertIsNone(select_known_certificate(n))
                intermediate, _ = direct(n, h)
                self.assertEqual(valuation_two(intermediate), 1)
                endpoint, word = direct(n, certificate.steps)
                self.assertEqual(word, certificate.word)
                self.assertLess(endpoint, n)
        self.assertTrue(contains(odd_even_odd_family(3).transport.certificate, 7))

    def test_pumped_family_original_target_and_identification(self):
        self.assertEqual(len(SEED_TAIL), 56)
        self.assertEqual(SEED_TAIL[:3], "111")
        for t in range(1, 21):
            family = pumped_seed_family(t)
            certificate = family.transport.certificate
            self.assertLessEqual(family.parameters["q"], 3 * t + 57)
            self.assertTrue(check_transport(family.transport).accepted)
            self.assertTrue(certificate.word.startswith(PUMP * t + SEED_TAIL))
            for lift in range(2):
                n = certificate.residue + lift * (1 << certificate.depth)
                self.assertEqual(valuation_two(n + 5), 3 * t + 2)
                self.assertIsNone(select_known_certificate(n))
                self.assertFalse(contains(odd_even_odd_family(2).transport.certificate, n))
                endpoint, word = direct(n, certificate.steps)
                self.assertEqual(word, certificate.word)
                self.assertLess(endpoint, n)
        seed = pumped_seed_family(1).transport.certificate
        self.assertEqual(seed.residue, 27)
        self.assertEqual(seed.steps, 59)
        self.assertEqual(direct(27, seed.steps)[0], 23)

    def test_selector_statuses_and_bounded_fallback(self):
        self.assertEqual(select_certificate(1).status, "terminal")
        self.assertEqual(select_certificate(7).source, "odd_even_odd")
        self.assertEqual(select_certificate(27).source, "pumped_seed")
        self.assertEqual(select_certificate(31).status, "coverage_gap")
        self.assertEqual(select_certificate(31, 1).status, "coverage_gap")
        fallback = select_certificate(31, 100)
        self.assertEqual(fallback.source, "bounded_fallback")
        self.assertTrue(check_transport(fallback.transport).accepted)
        for n in range(2, 10001):
            selection = select_certificate(n)
            if selection.status == "certified":
                self.assertTrue(contains(selection.certificate, n))
                self.assertTrue(check_transport(selection.transport).accepted)
                self.assertLess(direct(n, selection.certificate.steps)[0], n)
            else:
                self.assertEqual(selection.status, "coverage_gap")


if __name__ == "__main__":
    unittest.main(verbosity=2)
