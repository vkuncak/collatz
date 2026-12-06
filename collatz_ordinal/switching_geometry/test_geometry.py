import copy
import random
import unittest

from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.obligations.pumps import ExpandingBlock
from .geometry import describe_switch, unbounded_reset
from .polynomial_barrier import (
    check_collision, construct_collision, polynomial, valuation_two,
)


def multiply(first, second):
    result = [0] * (len(first) + len(second) - 1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            result[i + j] += a * b
    return result


class GeometryTests(unittest.TestCase):
    def test_affine_collision_with_bitlength_and_residue(self):
        witness = construct_collision(((1, 1), (5, 1)), 4)
        self.assertTrue(check_collision(witness))
        self.assertEqual((witness["start"], witness["endpoint"]), (8423, 14215))
        self.assertEqual(witness["common_features"],
                         {"bit_length": 14, "residue": 7, "valuations": [3, 2]})
        self.assertEqual(witness["word"], "1110")

    def test_root_avoidance_is_not_a_fixed_centre_trick(self):
        coefficients = [1]
        for h in range(2, 9):
            a = 3 ** h
            d = 1 << (a.bit_length() - 1)
            coefficients = multiply(coefficients, (a - (1 << h), a - d))
        witness = construct_collision((coefficients,), 12)
        self.assertEqual(witness["construction"]["chosen_h"], 9)
        self.assertTrue(check_collision(witness))

    def test_nonlinear_polynomials_against_direct_evaluation(self):
        randomizer = random.Random(20261206)
        for _ in range(80):
            forms = []
            for _ in range(randomizer.randrange(1, 6)):
                degree = randomizer.randrange(0, 5)
                coefficients = [randomizer.randrange(-32, 33) for _ in range(degree)]
                coefficients.append(randomizer.choice((-7, -3, 1, 2, 8)))
                forms.append(coefficients)
            witness = construct_collision(forms, randomizer.choice((0, 1, 4, 16)))
            self.assertTrue(check_collision(witness))
            for coefficients, expected in zip(forms, witness["common_features"]["valuations"]):
                for n in (witness["start"], witness["endpoint"]):
                    direct = sum(c * n ** j for j, c in enumerate(coefficients))
                    self.assertEqual(valuation_two(direct), expected)

    def test_large_precision_and_edge_cases(self):
        witness = construct_collision(((1 << 120, 1, 2), (-4,), (1, 0, 0)), 256)
        self.assertTrue(check_collision(witness))
        self.assertTrue(check_collision(construct_collision((), 0)))
        self.assertEqual(polynomial((1, 2, 0, 0)), (1, 2))
        for forms in (((0,),), ((True, 1),), ((),)):
            with self.assertRaises(ValueError):
                construct_collision(forms)
        for r in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                construct_collision(((1, 1),), r)

    def test_false_witnesses_rejected(self):
        witness = construct_collision(((1, 1), (5, 1)), 4)
        for field, bad in (("endpoint", witness["endpoint"] + 1), ("word", "0000"),
                           ("path", [witness["start"], witness["endpoint"]])):
            changed = copy.deepcopy(witness)
            changed[field] = bad
            self.assertFalse(check_collision(changed))
        changed = copy.deepcopy(witness)
        changed["common_features"]["valuations"][0] += 1
        self.assertFalse(check_collision(changed))

    def test_geometry_covers_all_valuation_regimes(self):
        regimes = set()
        comparisons = 0
        words = ("1", "11", "110", "1110", "011", "101")
        for source in words:
            p = ExpandingBlock.from_word(source)
            for target in words:
                q = ExpandingBlock.from_word(target)
                for n in range(2, 100):
                    result = describe_switch(source, target, n)
                    constant = p.delta * q.offset - q.delta * p.offset
                    self.assertEqual(result["constant"], constant)
                    self.assertEqual(result["target_valuation"], valuation_two(q.defect(n)))
                    regimes.add(result["regime"])
                    comparisons += 1
        self.assertEqual(comparisons, 3528)
        self.assertEqual(regimes, {"coincident transported centres", "nonresonant", "resonant"})
        with self.assertRaises(ValueError):
            describe_switch("1", "110", 7, "0")

    def test_unbounded_resets_before_original_target_descent(self):
        for j in (1, 2, 3, 10, 100):
            result = unbounded_reset(j)
            self.assertEqual(result["reset_odd_budget"], 6 * j - 1)
            self.assertEqual(result["initial_odd_budget"], 2)
            self.assertGreater(result["endpoint"], result["start"])
            self.assertEqual(result["switch_geometry"]["regime"], "resonant")
        self.assertEqual(unbounded_reset(1)["path"], [27, 41, 62, 31])
        self.assertEqual(unbounded_reset(2)["start"], 1819)


if __name__ == "__main__":
    unittest.main()
