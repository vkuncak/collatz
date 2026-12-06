import unittest
from dataclasses import replace
from unittest.mock import patch

from collatz_ordinal.adaptive_families.families import (
    phase_ladder_family, recommended_tail, reset_obstruction,
)
from collatz_ordinal.arithmetic.certificates import affine_word, check_certificate, shortcut
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import check_transport
from .parser import recognize, select_certificate
from .program import (
    Node, check_program, expand, family_program, make_program_certificate,
    materialize, summaries,
)


class AdaptiveDependencyTests(unittest.TestCase):
    def test_compressed_affine_summaries_and_dyadic_guards(self):
        programs = (
            (Node('phase', 1),),
            (Node('phase', 2), Node('repeat', 3, (0,))),
            (Node('phase', 3), Node('phase', 1), Node('repeat', 8, (1,)),
             Node('sequence', children=(0, 2))),
            (Node('phase', 2), Node('repeat', 0, (0,)), Node('sequence', children=(1,))),
            (Node('phase', 1), Node('repeat', 2, (0,)), Node('repeat', 3, (1,)),
             Node('sequence', children=(0, 2, 1))),
        )
        for nodes in programs:
            summary = summaries(nodes)[-1]
            word = expand(nodes, len(nodes) - 1)
            direct = affine_word(word)
            self.assertEqual((summary.steps, summary.odd_steps, summary.offset),
                             (direct.steps, direct.odd_steps, direct.offset))
            for n in range(1, 101):
                current, parities = n, ''
                for _ in range(summary.steps):
                    parities += str(current % 2)
                    current = shortcut(current)
                integrality = (3 ** summary.odd_steps * n + summary.offset) % (1 << summary.steps) == 0
                self.assertEqual(integrality, parities == word)

    def test_compressed_checker_does_not_expand_repeated_work(self):
        proof = family_program((3,) * 100, 1200)
        self.assertLessEqual(len(proof.nodes), 6)
        self.assertEqual(proof.steps, 6401)
        with patch('collatz_ordinal.adaptive_dependencies.program.expand',
                   side_effect=AssertionError('the checker must not expand')):
            self.assertTrue(check_program(proof).accepted)
        flat = materialize(proof)
        self.assertEqual(flat.steps, proof.steps)
        self.assertTrue(check_certificate(flat).accepted)

    def test_program_tampering_and_dependency_cycles_rejected(self):
        proof = family_program((2, 3, 2), 59)
        self.assertTrue(check_program(proof).accepted)
        for changed in (
            replace(proof, residue=proof.residue ^ 1),
            replace(proof, offset=proof.offset + 1),
            replace(proof, least=proof.least + 1),
            replace(proof, root=True),
            replace(proof, nodes=(Node('repeat', 2, (0,)),)),
            replace(proof, nodes=(Node('phase', True),)),
        ):
            self.assertFalse(check_program(changed).accepted)
        expanding = make_program_certificate((Node('phase', 2),), 0)
        self.assertFalse(check_program(expanding).accepted)
        terminal_cycle = make_program_certificate((Node('phase', 1),), 0, lower_bound=1)
        self.assertFalse(check_program(terminal_cycle).accepted)

    def test_parser_complete_on_general_guarded_phase_lists(self):
        cases = ((), (3,), (2, 3, 4), (5, 2, 3, 6), (3,) * 20, (2, 3) * 30)
        for phases in cases:
            h = recommended_tail(phases)
            family = phase_ladder_family(phases, h)
            direct = family.transport.certificate
            compressed = family_program(phases, h)
            self.assertEqual(materialize(compressed), direct)
            for q in (0, 1, 3):
                n = direct.least + q * (1 << direct.depth)
                parsed = recognize(n)
                self.assertTrue(parsed.accepted)
                self.assertEqual(parsed.phase_lengths, phases)
                self.assertEqual(parsed.final_odd_run, h)
                self.assertEqual(parsed.successful_level, len(phases) + 1)
                self.assertLess(parsed.consumed_prefix_bits, parsed.bit_budget)
                self.assertLess(parsed.successful_level, n.bit_length())
                self.assertLess(parsed.phase_reads, n.bit_length())
                self.assertTrue(all(0 <= after < before for before, after in parsed.dependency_trace))
                selection = select_certificate(n)
                self.assertEqual(selection.status, 'certified')
                self.assertTrue(check_transport(selection.transport).accepted)

    def test_new_shapes_and_exact_hierarchy_tiers(self):
        # These begin with run3 rather than the old repeated-110 prefix.
        for repetitions in (1, 2, 3):
            family = phase_ladder_family((3,) * repetitions, 59)
            n = family.transport.certificate.least
            self.assertEqual(recognize(n).successful_level, repetitions + 1)
            self.assertEqual(resolve(n, repetitions).selection.status, 'coverage_gap')
            self.assertEqual(resolve(n, repetitions + 1).selection.status, 'certified')

    def test_explicit_reset_complement_and_preserved_previous_successes(self):
        for j in (1, 2, 3, 10, 11, 30):
            obstruction = reset_obstruction(j)
            parsed = recognize(obstruction['start'])
            self.assertFalse(parsed.accepted)
            self.assertEqual(parsed.phase_lengths, (2, 6 * j - 1))
            self.assertIn('odd run of one', parsed.reason)
        for n in (1, 159, 327, 1819, 116507):
            before = resolve(n, 3).selection
            after = select_certificate(n)
            self.assertEqual(after, before)
            self.assertIn(after.status, ('certified', 'terminal'))
        # All input types and fallback levels are checked before any search.
        for value in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                recognize(value)
        for level in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                select_certificate(159, level)

    def test_parser_totality_bound_on_small_nonmembers(self):
        for n in range(1, 1001):
            parsed = recognize(n)
            if n == 1:
                self.assertEqual(parsed.status, 'terminal')
                continue
            self.assertLessEqual(parsed.consumed_prefix_bits, parsed.bit_budget)
            self.assertLessEqual(parsed.phase_reads, parsed.bit_budget // 3 + 1)
            self.assertTrue(all(0 <= after < before for before, after in parsed.dependency_trace))
            self.assertFalse(parsed.accepted)  # Every admitted class has n+5>2*9^59.


if __name__ == '__main__':
    unittest.main()
