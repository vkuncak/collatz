"""Cycle-3 guards, parameter families, symbolic suffixes, and original targets."""

import unittest
from fractions import Fraction

from collatz_ordinal.arithmetic.certificates import check_certificate, make_certificate, shortcut
from collatz_ordinal.transport.transport import check_transport, contains, pumped_seed_family
from .families import (
    TAILS, cylinder_union_density, maximal_odd_even_phase, pullback_family, seed_suffix_transfers,
    select_certificate, suffix_transfer, try_phase_transfer,
)


def direct(n, steps):
    bits = []
    for _ in range(steps):
        bits.append(str(n % 2))
        n = shortcut(n)
    return n, "".join(bits)


class SwitchingFamilyTests(unittest.TestCase):
    def test_actual_maximal_phase_and_unbounded_reset(self):
        for n in range(3, 2000, 2):
            phase = maximal_odd_even_phase(n)
            endpoint, word = direct(n, len(phase.word))
            self.assertEqual((endpoint, word), (phase.endpoint, phase.word))
            self.assertEqual(phase.endpoint % 2, 1)
            self.assertEqual(phase.odd_run_endpoint % 2, 0)
        # A diagnostic family: actual phase exits can reset the next odd
        # budget arbitrarily high while still above the original target.
        for j in range(1, 21):
            n = ((1 << (6 * j + 2)) - 13) // 9
            phase = maximal_odd_even_phase(n)
            self.assertEqual((phase.odd_run, phase.even_run), (2, 1))
            self.assertEqual(phase.endpoint, (1 << (6 * j - 1)) - 1)
            self.assertGreater(phase.endpoint, n)

    def test_fixed_tail_pullback_families(self):
        for name, template in TAILS.items():
            for h in range(2, 101):
                family = pullback_family(h, name)
                e = family.parameters["e"]
                certificate = family.transport.certificate
                self.assertLessEqual(e, h)
                self.assertTrue(check_transport(family.transport).accepted)
                for lift in range(4):
                    n = certificate.residue + lift * (1 << certificate.depth)
                    phase = maximal_odd_even_phase(n)
                    self.assertEqual((phase.odd_run, phase.even_run), (h, e))
                    self.assertTrue(contains(template.certificate, phase.endpoint))
                    endpoint, word = direct(n, certificate.steps)
                    self.assertEqual(word, certificate.word)
                    self.assertLess(endpoint, n)
        self.assertTrue(contains(pullback_family(3, "three_mod_sixteen").transport.certificate, 39))
        self.assertTrue(contains(pullback_family(2, "three_mod_sixteen").transport.certificate, 59))
        self.assertTrue(contains(pullback_family(4, "one_mod_four").transport.certificate, 79))

    def test_symbolic_suffix_transfer_cylinders(self):
        source = pumped_seed_family(1).transport.certificate
        for transfer in seed_suffix_transfers():
            certificate = transfer.transport.certificate
            self.assertTrue(check_certificate(certificate).accepted)
            self.assertEqual(certificate.least, transfer.suffix_least)
            self.assertLess(transfer.common_endpoint, transfer.source_least)
            self.assertLess(transfer.source_least, transfer.suffix_least)
            for lift in range(3):
                n = certificate.least + lift * (1 << certificate.depth)
                endpoint, word = direct(n, certificate.steps)
                self.assertEqual(word, certificate.word)
                self.assertLess(endpoint, n)
        with self.assertRaises(ValueError):
            suffix_transfer(source, source.steps)
        with self.assertRaises(ValueError):
            suffix_transfer(make_certificate(2, 1, "10"), 0)
        # The lower guard matters even when a parity matches.
        for transfer in seed_suffix_transfers():
            c = transfer.transport.certificate
            previous = c.least - (1 << c.depth)
            if previous >= 2:
                self.assertFalse(contains(c, previous))

    def test_original_target_controls_a_switch(self):
        phase = maximal_odd_even_phase(31)
        self.assertEqual(phase.endpoint, 121)
        invalid = try_phase_transfer(31, make_certificate(2, 1, "10"))
        self.assertEqual(invalid.endpoint, 91)
        self.assertFalse(invalid.accepted)
        valid = try_phase_transfer(79, make_certificate(2, 1, "10"))
        self.assertEqual(valid.phase.endpoint, 101)
        self.assertEqual(valid.endpoint, 76)
        self.assertTrue(valid.accepted)
        with self.assertRaises(ValueError):
            try_phase_transfer(79, make_certificate(4, 3, "1100"))

    def test_requested_inputs_use_uniform_mechanisms(self):
        expected = {
            31: "suffix_transfer", 39: "pullback_3_mod16",
            47: "suffix_transfer", 59: "pullback_3_mod16",
            63: "phase_transfer", 71: "suffix_transfer",
            79: "pullback_1_mod4", 91: "suffix_transfer",
        }
        for n, source in expected.items():
            selection = select_certificate(n)
            self.assertEqual(selection.status, "certified")
            self.assertEqual(selection.source, source)
            self.assertTrue(contains(selection.certificate, n))
            self.assertTrue(check_transport(selection.transport).accepted)
            self.assertLess(direct(n, selection.certificate.steps)[0], n)

    def test_selector_is_checked_and_retains_gaps(self):
        gaps = []
        for n in range(2, 10001):
            selection = select_certificate(n)
            if selection.status == "certified":
                self.assertTrue(contains(selection.certificate, n))
                self.assertTrue(check_transport(selection.transport).accepted)
                self.assertLess(direct(n, selection.certificate.steps)[0], n)
            else:
                self.assertEqual(selection.status, "coverage_gap")
                gaps.append(n)
        self.assertTrue(gaps)
        self.assertEqual(select_certificate(1).status, "terminal")
        self.assertEqual(select_certificate(gaps[0], 1).status, "coverage_gap")
        self.assertEqual(select_certificate(gaps[0], 1000).source, "bounded_fallback")

    def test_density_handles_overlapping_families(self):
        certificates = [make_certificate(1, 0, "0"), make_certificate(2, 0, "0"),
                        make_certificate(2, 1, "10")]
        self.assertEqual(cylinder_union_density(certificates), Fraction(3, 4))
        certificates += [pullback_family(h, name).transport.certificate
                         for h in range(2, 6) for name in TAILS]
        depth = max(c.depth for c in certificates)
        covered = sum(any(residue % (1 << c.depth) == c.residue for c in certificates)
                      for residue in range(1 << depth))
        self.assertEqual(cylinder_union_density(certificates), Fraction(covered, 1 << depth))


if __name__ == "__main__":
    unittest.main(verbosity=2)
