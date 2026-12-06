import unittest
from collatz_ordinal.arithmetic.certificates import affine_word, shortcut
from collatz_ordinal.obligations.pumps import ExpandingBlock, collapse
from .dictionary import (
    blocks, coupling, signed_v2, common_prefix_length, common_center_rank,
    common_center_step, switch_guard, reset_witness, collision_witness,
    exact_valuation_vector, repeat_vector,
)


class SwitchingDictionaryTests(unittest.TestCase):
    def test_common_center_arbitrary_switching_exact_bound(self):
        examples = [
            (('1', '11', '111'), (1 << 30) - 1, ['111', '1', '11'] * 5, 30),
            (('110', '110110', '110110110'), (1 << 36) - 5,
             ['110110110', '110', '110110'] * 2, 36),
        ]
        for words, n, schedule, expected in examples:
            initial = common_center_rank(words, n)
            self.assertEqual(initial, expected)
            used = 0
            for chosen in schedule:
                event = common_center_step(words, chosen, n)
                direct = n
                for bit in chosen:
                    self.assertEqual(direct % 2, int(bit))
                    direct = shortcut(direct)
                self.assertEqual(direct, event['endpoint'])
                used += event['shortcut_steps']
                n = event['endpoint']
                self.assertEqual(common_center_rank(words, n), initial - used)
            self.assertEqual(used, expected)
            self.assertEqual(common_center_rank(words, n), 0)
            self.assertTrue(all(not block.compatible(n) for block in blocks(words)))
            self.assertGreater(n, 1)  # Dictionary halting is not reaching 1.

    def test_prefix_free_pair_geometry(self):
        for words in (('110', '101', '011', '111'), ('1', '011')):
            dictionary = blocks(words)
            for first in dictionary:
                for second in dictionary:
                    if first == second:
                        continue
                    c = signed_v2(coupling(first, second))
                    self.assertEqual(c, common_prefix_length(first.word, second.word))
                    self.assertLess(c, min(first.length, second.length))

    def test_constructive_unbounded_resets(self):
        for first, second in (('110', '101'), ('1', '011')):
            for desired in (1, 2, 5, 16, 64):
                event = reset_witness(first, second, desired)
                direct = event['start']
                for bit in event['prefix']:
                    self.assertEqual(direct % 2, int(bit))
                    direct = shortcut(direct)
                self.assertEqual(event['repeat_vector_before'], (1, 0))
                self.assertEqual(event['repeat_vector_after_first'], (0, desired))
                self.assertEqual(event['guard']['first_residual_valuation'],
                                 event['guard']['coupling_valuation'])

    def test_naive_aggregates_increase_and_complete_vector_returns(self):
        first = collapse('110', 619)
        self.assertEqual((first.repeats, first.endpoint), (1, 697))
        before, after = repeat_vector(('110', '101'), 619), repeat_vector(('110', '101'), 697)
        self.assertGreater(max(after), max(before))
        self.assertGreater(sum(after), sum(before))
        self.assertGreater(sorted(after, reverse=True), sorted(before, reverse=True))
        self.assertEqual(exact_valuation_vector(('110', '101'), 619), (4, 1))
        self.assertEqual(exact_valuation_vector(('110', '101'), 697), (1, 6))
        witness = collision_witness(('110', '101', '011', '111'), '110', '101', 4331)
        self.assertEqual(witness['states'], [4331, 4873, 5483])
        self.assertEqual(witness['valuation_vectors'][0], witness['valuation_vectors'][-1])
        self.assertEqual(witness['bit_lengths'], [13, 13, 13])
        self.assertEqual(witness['residues_mod_64'][0], witness['residues_mod_64'][-1])

    def test_arbitrarily_long_finite_switching_prefix(self):
        first, second, pairs = '110', '101', 12
        prefix = (first + second) * (pairs + 1)
        affine = affine_word(prefix)
        n = affine.residue + (1 << affine.steps)
        initial_vector = exact_valuation_vector((first, second), n)
        for _ in range(pairs):
            left = collapse(first, n)
            self.assertEqual(left.repeats, 1)
            switch_guard(first, second, left.endpoint)
            right = collapse(second, left.endpoint)
            self.assertEqual(right.repeats, 1)
            switch_guard(second, first, right.endpoint)
            n = right.endpoint
            self.assertEqual(exact_valuation_vector((first, second), n), initial_vector)

    def test_invalid_dictionary_and_guard_rejected(self):
        with self.assertRaises(ValueError):
            common_center_rank(('110', '101'), 4331)
        with self.assertRaises(ValueError):
            reset_witness('1', '111', 3)
        with self.assertRaises(ValueError):
            reset_witness('110', '101', True)
        with self.assertRaises(ValueError):
            switch_guard('110', '101', 4331)  # First phase not exhausted.
        with self.assertRaises(ValueError):
            collision_witness(('110', '101'), '110', '101', 4332)
        with self.assertRaises(ValueError):
            common_center_rank(('1', '11'), 1)


if __name__ == '__main__':
    unittest.main()
