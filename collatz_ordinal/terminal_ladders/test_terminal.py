"""Independent semantic, hierarchy, completeness, and target checks."""
from dataclasses import replace
from itertools import product
import unittest

from collatz_ordinal.adaptive_dependencies.program import check_program, materialize
from collatz_ordinal.arithmetic.certificates import check_certificate
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_families.families import phase_ladder_family
from collatz_ordinal.sharpened_dependencies.parser import select_certificate as previous_select
from collatz_ordinal.transport.transport import check_transport
from .parser import recognize, select_certificate
from .program import check_family, contains, make_family


def actual_replay(n, word):
    current = n
    for bit in word:
        if current <= 1 or current % 2 != int(bit):
            raise AssertionError('the claimed word is not a stopped actual execution prefix')
        current = (3 * current + 1) // 2 if current % 2 else current // 2
    return current


class TerminalLadderTests(unittest.TestCase):
    def test_exact_program_semantics_and_residue_lifts(self):
        parameters = [
            ((), 3, 4), ((), 4, 4), ((), 5, 6), ((2,), 3, 4),
            ((2,), 5, 6), ((2, 2, 2), 4, 5), ((3,), 3, 4),
            ((2, 3, 2), 5, 8), ((2,) * 10, 3, 8), ((3,) * 5, 8, 19),
        ]
        for phases, h, q in parameters:
            family = make_family(phases, h, q)
            self.assertTrue(check_family(family))
            flat = materialize(family.program)
            self.assertTrue(check_certificate(flat).accepted)
            for lift in (0, 1, 5):
                n = family.program.least + (lift << family.program.depth)
                self.assertTrue(contains(family, n))
                end = actual_replay(n, flat.word)
                self.assertLess(end, n)
                result = recognize(n)
                self.assertTrue(result.accepted)
                self.assertEqual(result.phase_lengths, phases)
                self.assertEqual(result.final_odd_run, h)
                self.assertGreaterEqual(result.tail_pairs, q)
                self.assertLessEqual(result.endpoint, end)
                self.assertEqual(actual_replay(n, materialize(result.family.program).word), result.endpoint)

    def test_exact_frozen_tiers_and_strict_public_gain(self):
        for phases, h, q in [
            ((), 4, 4), ((2,), 5, 6), ((2, 2, 2), 4, 5),
            ((2, 2, 2), 3, 4), ((2, 2, 2, 2), 3, 4), ((3,) * 5, 8, 19),
        ]:
            family = make_family(phases, h, q)
            for lift in (0, 1):
                n = family.program.least + (lift << family.program.depth)
                level = len(phases) + 1
                self.assertEqual(resolve(n, level - 1).selection.status, 'coverage_gap')
                success = resolve(n, level)
                self.assertEqual(success.level, level)
                self.assertEqual(success.selection.status, 'certified')
                self.assertTrue(materialize(family.program).word.startswith(success.certificate.word))
        self.assertEqual(previous_select(305147).status, 'coverage_gap')
        self.assertEqual(select_certificate(305147).status, 'certified')

    def test_full_previous_grammar_preservation_on_independent_samples(self):
        for phases, h in [((), 3), ((2,) * 4, 3), ((3, 2), 5), ((2, 5), 10),
                          ((2,) * 12, 12), ((3,) * 19, 59)]:
            old = phase_ladder_family(phases, h).transport.certificate
            for lift in (0, 1):
                n = old.least + (lift << old.depth)
                new = recognize(n)
                self.assertTrue(new.accepted)
                self.assertEqual(new.successful_level, len(phases) + 1)
                self.assertGreaterEqual(new.tail_pairs, 2 * h)
        for n in (1, 2, 27, 159, 327, 1819, 116507, 23379963):
            self.assertEqual(select_certificate(n).status, previous_select(n).status)

    def test_tight_input_bounds_and_parser_totality(self):
        self.assertGreater(3 ** 12, 1 << 19)
        for n in range(1, 20001):
            result = recognize(n)
            if n > 1:
                self.assertEqual(result.bit_budget, 5 * n.bit_length())
                self.assertLessEqual(result.phase_reads, result.bit_budget // 3 + 1)
                self.assertTrue(all(before > after >= 0 for before, after in result.dependency_trace))
            if result.accepted:
                self.assertLess(result.consumed_bits, 5 * n.bit_length())
                self.assertLess(result.family.program.steps, 6 * n.bit_length())
                self.assertLess(result.successful_level, 2 * n.bit_length())
                self.assertLess(19 * result.tail_pairs, 12 * n.bit_length())
                self.assertLess(2 * result.consumed_bits, 15 * result.tail_pairs)

    def test_original_target_failure_despite_a_long_local_descent(self):
        j = 43
        n = ((1 << (6 * j + 2)) - 13) // 9
        u = (3 ** (6 * j - 1) - 1) // 2
        q = (((u - 1) & -(u - 1)).bit_length() - 1) // 2
        self.assertEqual(q, 4)
        z = 1 + 3 ** q * ((u - 1) >> (2 * q))
        self.assertLess(z, u)
        self.assertGreater(z, n)
        result = recognize(n)
        self.assertFalse(result.accepted)
        self.assertIn('original-target', result.reason)

    def test_guards_cutoffs_and_tier_metadata_reject_tampering(self):
        family = make_family((2, 2, 2), 4, 5)
        p = family.program
        self.assertFalse(check_family(replace(family, final_odd_run=5)))
        self.assertFalse(check_family(replace(family, phase_lengths=(2, 2))))
        self.assertFalse(check_program(replace(p, residue=p.residue ^ 1)).accepted)
        self.assertFalse(check_program(replace(p, offset=p.offset + 1)).accepted)
        self.assertFalse(check_program(replace(p, least=p.least + 1)).accepted)
        self.assertFalse(contains(family, p.least + 1))
        for args in [((), 2, 4), ((), 3, 3), ((1,), 3, 6), ((), 10, 4)]:
            with self.assertRaises(ValueError):
                make_family(*args)
        for n in (0, -1, True, 3.5):
            with self.assertRaises(ValueError):
                recognize(n)

    def test_parameter_completeness_against_independent_flat_words(self):
        cases = 0
        for length in range(3):
            for phases in product((2, 3, 5), repeat=length):
                for h in (3, 4, 5, 7):
                    for q in (4, 5, 7, 10):
                        try:
                            family = make_family(phases, h, q)
                        except ValueError:
                            continue
                        n = family.program.least
                        word = ''.join('1' * a + '0' for a in phases) + '1' * h + '0' + '10' * q
                        self.assertLess(actual_replay(n, word), n)
                        self.assertTrue(recognize(n).accepted)
                        result = select_certificate(n)
                        self.assertTrue(check_transport(result.transport).accepted)
                        cases += 1
        self.assertGreater(cases, 0)


if __name__ == '__main__':
    unittest.main()
