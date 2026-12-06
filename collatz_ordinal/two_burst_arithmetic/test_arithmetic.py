"""Independent finite checks for the proved Cycle-9 arithmetic statements."""

from dataclasses import replace
from fractions import Fraction
import unittest

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.arithmetic.certificates import (
    affine_word, check_certificate, make_certificate, shortcut,
)
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.terminal_ladders.parser import recognize as cycle7_recognize
from collatz_ordinal.terminal_ladders.parser import select_certificate as cycle7_select
from collatz_ordinal.transport.transport import contains
from collatz_ordinal.two_burst.parser import recognize, select_certificate
from collatz_ordinal.two_burst.program import Burst, make_family

from .arithmetic import (
    BurstSpec, FlatFamily, check_family, check_uniform_family,
    delayed_terminal_family, flat_family, guaranteed_public_gain_density,
    replay_family, replay_uniform_family, reset_first_tail,
    strict_gain_subfamily_density, uniform_bank_and_pump_audit,
    uniform_endpoint, uniform_family,
)


class ArithmeticTests(unittest.TestCase):
    def test_independent_flat_compressed_and_direct_parity(self):
        specs = (
            (BurstSpec((2,), 1),),
            (BurstSpec((3,), 2),),
            (BurstSpec((2, 2, 4), 6),),
            (BurstSpec((2,), 1), BurstSpec((2,), 1)),
            (BurstSpec((3,), 1), BurstSpec((2, 2, 3), 4)),
            (BurstSpec((4,), 2), BurstSpec((2, 3), 7)),
        )
        for bursts in specs:
            flat = flat_family(bursts)
            compressed = make_family(tuple(Burst(b.phase_lengths, b.tail_pairs) for b in bursts))
            self.assertEqual(flat.certificate, materialize(compressed.program))
            for lift in (0, 1, 3):
                n = flat.certificate.least + lift * (1 << flat.certificate.depth)
                result = replay_family(flat, n)
                current = n
                for bit in flat.certificate.word:
                    self.assertEqual(str(current % 2), bit)
                    current = shortcut(current)
                self.assertEqual(result["endpoint"], current)
                self.assertLess(current, n)

    def test_uniform_formula_and_maximal_parser_extension(self):
        for t, h in ((0, 3), (1, 3), (2, 3), (3, 3), (4, 4), (3, 5), (0, 8), (3, 8), (12, 12)):
            family = uniform_family(t, h)
            self.assertTrue(check_uniform_family(family))
            for lift in (0, 2):
                n = family.certificate.least + lift * (1 << family.certificate.depth)
                result = replay_uniform_family(family, n)
                parsed = recognize(n)
                self.assertTrue(parsed.accepted)
                self.assertEqual(len(parsed.bursts), 2)
                self.assertEqual(parsed.bursts[0].tail_pairs, 1)
                self.assertGreaterEqual(parsed.bursts[1].tail_pairs, 2 * h)
                self.assertTrue(materialize(parsed.family.program).word.startswith(family.certificate.word))
                self.assertLessEqual(parsed.endpoint, result["endpoint"])
                self.assertEqual(uniform_endpoint(family, n), result["endpoint"])
                self.assertGreater(result["bursts"][0]["endpoint"], n)
                self.assertEqual(cycle7_recognize(n).status, "coverage_gap")
                if h >= 8:
                    self.assertGreater(result["after_h_final_pairs"], n)

    def test_uniform_exact_frozen_tier_and_clipped_prefix(self):
        for t, h in ((0, 3), (1, 3), (2, 3), (3, 3), (4, 4), (2, 5), (3, 5), (6, 8)):
            family = uniform_family(t, h)
            for lift in (0, 1):
                n = family.certificate.least + lift * (1 << family.certificate.depth)
                for tier in range(t + 1):
                    self.assertEqual(resolve(n, tier).selection.status, "coverage_gap")
                selection = resolve(n, t + 1).selection
                self.assertEqual(selection.status, "certified")
                self.assertTrue(family.certificate.word.startswith(selection.certificate.word))
                if t >= 3:
                    self.assertEqual(cycle7_select(n).status, "coverage_gap")
                    self.assertEqual(select_certificate(n).status, "certified")

    def test_delayed_terminal_exact_tier_and_strict_new_cylinder(self):
        cases = (((), 3, 4), ((2,), 3, 4), ((2, 2), 3, 4), ((3, 2), 4, 7))
        for phases, h, q in cases:
            family = delayed_terminal_family(phases, h, q)
            for lift in (0, 1):
                n = family.certificate.least + lift * (1 << family.certificate.depth)
                result = replay_family(family.flat, n)
                self.assertEqual(result["bursts"][0]["endpoint"], Fraction(81 * n + 73, 64))
                self.assertGreater(result["bursts"][0]["endpoint"], n)
                for tier in range(family.minimum_tier):
                    self.assertEqual(resolve(n, tier).selection.status, "coverage_gap")
                selected = resolve(n, family.minimum_tier).selection
                self.assertEqual(selected.status, "certified")
                self.assertTrue(family.certificate.word.startswith(selected.certificate.word))
                self.assertEqual(cycle7_recognize(n).status, "coverage_gap")
        fixed = delayed_terminal_family((2, 2), 3, 4)
        self.assertEqual((fixed.certificate.depth, fixed.certificate.least), (24, 9709639))
        self.assertEqual(replay_family(fixed.flat)["endpoint"], 8304283)
        self.assertEqual(cycle7_select(fixed.certificate.least).status, "coverage_gap")

    def test_original_target_cutoff_and_changed_guard_negative_controls(self):
        # A general affine-word control: contracting slope243/256 still
        # sends7 to8.  This word is outside the two-burst language.
        word = "11101001"
        value = affine_word(word)
        negative = make_certificate(len(word), value.residue, word)
        self.assertEqual(value.residue, 7)
        self.assertFalse(check_certificate(negative).accepted)
        family = flat_family((BurstSpec((3,), 2),))
        self.assertEqual(family.certificate.lower_bound, 22)
        current = 7
        for bit in word:
            self.assertEqual(str(current % 2), bit)
            current = shortcut(current)
        self.assertEqual(current, 8)
        with self.assertRaises(ValueError):
            replay_family(family, 7)
        # A descending tail relative to its own entry does not close the
        # original target: P3 T1 is still strictly expanding overall.
        with self.assertRaises(ValueError):
            flat_family((BurstSpec((3,), 1),))
        forged = FlatFamily(family.bursts, replace(family.certificate, lower_bound=2))
        self.assertFalse(check_family(forged))
        changed = replace(family.certificate, residue=family.certificate.residue + 1)
        self.assertFalse(check_family(FlatFamily(family.bursts, changed)))
        with self.assertRaises(ValueError):
            uniform_family(4, 3)
        with self.assertRaises(ValueError):
            BurstSpec((True,), 1)
        with self.assertRaises(ValueError):
            flat_family((BurstSpec((2,), 1),) * 3)

    def test_reset_uniform_raw_obstruction_and_public_scope(self):
        for j in range(1, 41):
            result = reset_first_tail(j)
            self.assertGreater(result["first_tail_endpoint"], result["original_start"])
            if result["valuation_3j_minus_1"] % 2 == 0:
                self.assertEqual(result["raw_two_burst_status"], "coverage_gap")
                self.assertFalse(result["second_burst_can_start"])
                self.assertFalse(recognize(result["original_start"]).accepted)
            if j % 2 == 0:
                self.assertGreater(result["after_following_even_run"], result["original_start"])
        # This raw-language obstruction must not be called a public gap.
        self.assertEqual(select_certificate(1819).status, "certified")
        self.assertEqual(cycle7_select(1819).status, "certified")

    def test_bank_pump_and_disjoint_density(self):
        audit = uniform_bank_and_pump_audit()
        self.assertEqual((audit["bank_size"], audit["odd_bank_size"]), (58, 36))
        self.assertEqual(audit["h5_pumped_seed_first_mismatch_position"], 13)
        self.assertEqual(strict_gain_subfamily_density(), Fraction(1, 1036124160))
        partial = sum((Fraction(1, 1 << (3 * t + 5 * h + 6))
                       for t in range(3, 10) for h in range(t, 15)), Fraction())
        self.assertLess(partial, strict_gain_subfamily_density())
        self.assertEqual(guaranteed_public_gain_density(), Fraction(8033, 132623892480))
        self.assertEqual(uniform_family(3, 3).certificate.residue % 8, 3)
        self.assertEqual(delayed_terminal_family((2, 2), 3, 4).certificate.residue % 8, 7)


if __name__ == "__main__":
    unittest.main()
