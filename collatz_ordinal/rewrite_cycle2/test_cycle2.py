import itertools
import unittest
from collatz_ordinal.ordinals.polynomial import CantorPolynomial
from collatz_ordinal.rewriting.rules import (
    DIGITS, decode, encode_binary, normalize_admin, rewrites, shortcut,
)
from .quotient import arithmetic_cost, binary_macrostep, lift_rank, restrict_rank
from .window_witnesses import WITNESSES, check_witness, window_profile


class QuotientAndWindowTests(unittest.TestCase):
    def test_exact_canonical_macrostep(self):
        for n in range(2, 501):
            final, trace = binary_macrostep(n)
            self.assertEqual(final, encode_binary(shortcut(n)))
            self.assertEqual(len(trace), n.bit_length() if n % 2 else 1)
            self.assertEqual(sum(s.rule.kind != 'administrative' for s in trace), 1)
        with self.assertRaises(ValueError):
            binary_macrostep(1)

    def test_semantic_fibers_have_one_binary_normal_form(self):
        normal_forms = {}
        for length in range(5):
            for symbols in itertools.product(DIGITS, repeat=length):
                word = 'L' + ''.join(symbols) + 'R'
                n = decode(word)
                normal, _ = normalize_admin(word)
                self.assertEqual(normal, encode_binary(n))
                normal_forms.setdefault(n, set()).add(normal)
                self.assertLessEqual(length, n.bit_length() - 1)
        self.assertTrue(all(len(forms) == 1 for forms in normal_forms.values()))

    def test_ordinal_lift_on_an_explicit_closed_arithmetic_domain(self):
        # Independently checkable finite rank table, including a limit crossing.
        # It is a positive control, not a universal arithmetic rank proposal.
        rho_table = {
            1: (), 2: (1,), 4: (2,), 8: (0, 1),
            5: (1, 1), 16: (1, 1), 3: (2, 1),
        }
        rho = lambda n: CantorPolynomial(rho_table[n])
        for n in rho_table:
            if n > 1:
                self.assertLess(rho(shortcut(n)), rho(n))
        rank = lambda w: lift_rank(w, rho)
        for length in range(5):
            for symbols in itertools.product(DIGITS, repeat=length):
                word = 'L' + ''.join(symbols) + 'R'
                if decode(word) not in rho_table:
                    continue
                for step in rewrites(word):
                    self.assertLess(rank(step.after), rank(word))
        for n in rho_table:
            if n > 1:
                self.assertLess(restrict_rank(shortcut(n), rank), restrict_rank(n, rank))

    def test_all_explicit_window_collisions(self):
        for case in WITNESSES:
            witness = check_witness(*case)
            self.assertEqual(witness['first_distinguishing_window_length'], case[0] + 1)
            self.assertEqual(witness['endpoint_admin_potentials'], [0, 0])
            self.assertEqual(witness['endpoint_inversions'], [0, 0])
        largest = check_witness(*WITNESSES[-1])
        self.assertEqual(largest['endpoint_ten_ranks'], [0, 0])

    def test_witnesses_survive_arbitrary_string_contexts(self):
        contexts = ('', 'L', 'R', 'ftt', 'L0R', 't2LffR')
        for maximum, start, _, endpoint in WITNESSES:
            before, after = encode_binary(start), encode_binary(endpoint)
            for prefix in contexts:
                for suffix in contexts:
                    self.assertEqual(window_profile(prefix + before + suffix, maximum),
                                     window_profile(prefix + after + suffix, maximum))

    def test_invalid_witness_and_terminal_step_rejected(self):
        with self.assertRaises(ValueError):
            check_witness(5, 319911, 65, 316297)
        with self.assertRaises(ValueError):
            check_witness(2, 2, 2, 2)
        with self.assertRaises(ValueError):
            check_witness(6, 319911, 65, 316295)


if __name__ == '__main__':
    unittest.main()
