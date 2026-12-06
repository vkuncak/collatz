import itertools
import unittest

from collatz_ordinal.arithmetic.certificates import affine_word, shortcut
from .pumps import ExpandingBlock, collapse, local_features


def direct_parities(n, count):
    bits = []
    for _ in range(count):
        bits.append(str(n % 2))
        n = shortcut(n)
    return "".join(bits), n


class PumpTests(unittest.TestCase):
    def test_all_small_expanding_words_against_direct_dynamics(self):
        tested = 0
        for k in range(1, 7):
            for bits in itertools.product("01", repeat=k):
                word = "".join(bits)
                if 3 ** word.count("1") <= 1 << k:
                    continue
                block = ExpandingBlock.from_word(word)
                for n in range(2, 100):
                    prefix, _ = direct_parities(n, k)
                    self.assertEqual(block.compatible(n), prefix == word)
                    result = collapse(word, n)
                    repeated, endpoint = direct_parities(n, result.shortcut_steps)
                    self.assertEqual(repeated, word * result.repeats)
                    self.assertEqual(endpoint, result.endpoint)
                    next_word, _ = direct_parities(endpoint, k)
                    self.assertNotEqual(next_word, word)
                    self.assertEqual(result.repeats, block.rank(n))
                    tested += 1
        self.assertEqual(tested, 3822)  # 39 expanding words, each at 98 inputs.

    def test_arbitrarily_long_symbolic_repeat_families(self):
        for word in ("1", "110", "1110", "10111"):
            block = ExpandingBlock.from_word(word)
            for repeats in (1, 5, 20, 100):
                expanded = affine_word(word * repeats)
                modulus = 1 << expanded.steps
                n = next(expanded.residue + multiplier * modulus for multiplier in (1, 2)
                         if block.defect(expanded.residue + multiplier * modulus) % (2 * modulus) != 0)
                result = collapse(word, n)
                self.assertEqual(result.repeats, repeats)
                current = n
                for remaining in range(repeats, 0, -1):
                    self.assertEqual(block.rank(current), remaining)
                    current = block.step(current)
                self.assertEqual(current, result.endpoint)

    def test_conventions_and_invalid_blocks(self):
        with self.assertRaises(ValueError):
            collapse("1", 1)
        for word in ("", "0", "10", "1x"):
            with self.assertRaises(ValueError):
                ExpandingBlock.from_word(word)
        self.assertEqual(collapse("110", 27).endpoint, 31)
        self.assertEqual(collapse("110", 27).repeats, 1)
        self.assertEqual(collapse("1", 31).endpoint, 242)
        self.assertEqual(collapse("1", 31).repeats, 5)
        self.assertEqual(collapse("1", 8).repeats, 0)

    def test_local_rank_tuple_is_not_a_global_measure(self):
        path = [12, 6, 3, 5, 8]
        self.assertTrue(all(shortcut(x) == y for x, y in zip(path, path[1:])))
        self.assertEqual(local_features(path[0]), (0, 0, 4))
        self.assertEqual(local_features(path[0]), local_features(path[-1]))


if __name__ == "__main__":
    unittest.main()
