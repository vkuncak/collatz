from copy import deepcopy
from fractions import Fraction
import unittest

from collatz_ordinal.arithmetic.certificates import affine_word, shortcut
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_families.families import (
    admitted_phase_lists, bank_exclusion_audit, check_sharpened_family,
    least_representative_above_tier, phase_ladder_family, recommended_tail,
    replay_family, reset_obstruction,
)
from collatz_ordinal.transport.transport import check_transport, make_transport


class SharpenedFamilyTests(unittest.TestCase):
    def test_complete_bank_premise_and_two_way_prefix_exclusion(self):
        audit = bank_exclusion_audit()
        self.assertEqual((audit["bank_size"], audit["odd_bank_size"]), (58, 36))
        self.assertEqual(audit["longest_initial_alternating_prefix"], 6)
        odd = [word for word in audit["words"] if word.startswith("1")]
        for h in range(3, 9):
            word = phase_ladder_family((), h).transport.certificate.word
            self.assertNotIn("00", word)
            self.assertIn("10101010", word)
            for source in odd:
                self.assertFalse(word.startswith(source) or source.startswith(word))
                child = "10" * (2 * h)
                self.assertFalse(child.startswith(source) or source.startswith(child))

    def test_boundary_h2_entire_class_is_already_base_covered(self):
        word = "110" + "10" * 4
        transport = make_transport(len(word), affine_word(word).residue, (word,))
        self.assertTrue(check_transport(transport).accepted)
        cert = transport.certificate
        self.assertEqual(cert.least, 683)
        self.assertTrue(word.startswith("11010"))
        for lift in range(4):
            n = cert.least + (lift << cert.depth)
            source = resolve(n, 0)
            self.assertEqual(source.selection.status, "certified")
            self.assertEqual(source.certificate.word, "11010")
        with self.assertRaises(ValueError):
            phase_ladder_family((), 2)
        # Under the same amplitude budget all h1/h2 possibilities are these.
        for h, max_t in [(1, 1), (2, 2)]:
            self.assertGreater(Fraction(27, 16), Fraction(32, 27) ** h)
            self.assertGreater(Fraction(9, 8) ** (max_t + 1), Fraction(32, 27) ** h)
            for t in range(max_t + 1):
                word = "110" * t + "1" * h + "0" + "10" * (2 * h)
                cert = make_transport(len(word), affine_word(word).residue, (word,)).certificate
                self.assertEqual(resolve(cert.least, 3).selection.status, "certified")

    def test_sharp_actual_guards_original_target_and_tiers(self):
        pairs = [(phases, 3) for phases in admitted_phase_lists(3)]
        pairs += [((3,), 4), ((2, 3), 4), ((3, 2), 4), ((2, 2), 5),
                  ((2, 5, 2), 10), ((7, 4), recommended_tail((7, 4)))]
        for phases, h in pairs:
            family = phase_ladder_family(phases, h)
            self.assertTrue(check_sharpened_family(family).accepted)
            cert = family.transport.certificate
            for lift in range(2):
                n = cert.least + (lift << cert.depth)
                replay = replay_family(family, n)
                current = n
                for bit in cert.word:
                    self.assertEqual(current % 2, int(bit))
                    current = shortcut(current)
                self.assertEqual(current, replay["endpoint"])
                self.assertLess(current, n)
                self.assertEqual(resolve(n, len(phases)).selection.status, "coverage_gap")
                success = resolve(n, len(phases) + 1)
                self.assertEqual(success.selection.status, "certified")
                self.assertTrue(cert.word.startswith(success.certificate.word))

    def test_terminal_five_pumped_seed_edge_case(self):
        for phases in [(2,), (2, 2)]:
            family = phase_ladder_family(phases, 5)
            suffix = family.transport.certificate.word[3 * len(phases):]
            self.assertTrue(suffix.startswith("1111101010"))
            self.assertFalse(suffix.startswith("1111101011"))
            self.assertEqual(resolve(family.transport.certificate.least, 0).selection.status, "coverage_gap")
        preliminary_five = phase_ladder_family((2, 5, 2), 10)
        self.assertTrue(preliminary_five.transport.certificate.word.startswith("11011111011"))

    def test_preserved_target_and_claim_tampering(self):
        family = phase_ladder_family((2, 2), 3)
        replay = replay_family(family)
        first = replay["tail"]["sources"][0]
        self.assertLess(first["endpoint"], first["start"])
        self.assertGreater(first["endpoint"], replay["original_target"])
        words = tuple("1" * a + "0" for a in family.phase_lengths + (family.h,)) + ("10",)
        bad = make_transport(max(sum(map(len, words)), replay["original_target"].bit_length()),
                             replay["original_target"], words)
        self.assertFalse(check_transport(bad).accepted)
        cases = []
        for key, value in [("h", 2), ("successful_level", 2), ("phase_lengths", [2, 1])]:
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
            self.assertFalse(check_sharpened_family(item).accepted)

    def test_exhaustive_parameter_minimum(self):
        self.assertEqual(list(admitted_phase_lists(3)), [(), (2,), (2, 2), (2, 2, 2), (2, 2, 2, 2)])
        minimum = least_representative_above_tier(3)
        self.assertEqual(minimum["least_input"], 23379963)
        self.assertEqual(minimum["phase_lengths"], [2, 2, 2, 2])
        self.assertEqual(minimum["h"], 3)
        self.assertEqual(minimum["candidate_families_checked"], 63)
        self.assertEqual(minimum["inspected_h"], [3, 4, 5, 6, 7])
        self.assertGreaterEqual(minimum["excluded_input_lower_bound_plus_five"], minimum["least_input"] + 5)
        self.assertEqual(resolve(minimum["least_input"], 3).selection.status, "coverage_gap")
        self.assertEqual(resolve(minimum["least_input"], 5).selection.status, "certified")

    def test_reset_obstruction_survives_sharper_threshold(self):
        for j in list(range(1, 31)) + [100]:
            item = reset_obstruction(j)
            self.assertEqual(item["phase_lengths_before_one_run"], [2, 6 * j - 1])
            self.assertLess(item["actual_tail_valuation"], item["required_tail_valuation"])
            self.assertEqual(item["next_odd_run"], 1)
            self.assertEqual(item["family_status"], "coverage_gap")


if __name__ == "__main__":
    unittest.main()
