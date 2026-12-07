#!/usr/bin/env python3
"""Exact finite controls of algebraic interfaces, never of the deep theorem."""

from fractions import Fraction as F
from functools import reduce
from hashlib import sha256
from itertools import product
import json
from math import gcd, lcm
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def valuation(x, p):
    x = F(x)
    if not x:
        raise ValueError("valuation of zero is not needed in this checker")
    a, b = abs(x.numerator), x.denominator
    result = 0
    while a % p == 0:
        a //= p
        result += 1
    while b % p == 0:
        b //= p
        result -= 1
    return result


def pnorm(x, p):
    x = F(x)
    return F(0) if not x else F(p) ** (-valuation(x, p))


def sproduct(x):
    x = F(x)
    return abs(x) * pnorm(x, 2) * pnorm(x, 3)


def height(x):
    x = F(x)
    return max(abs(x.numerator), x.denominator)


def primitive(z):
    common_denominator = lcm(*(x.denominator for x in z))
    integers = [x.numerator * (common_denominator // x.denominator) for x in z]
    common_numerator = reduce(gcd, map(abs, integers))
    assert common_numerator
    return F(common_numerator, common_denominator), [a // common_numerator for a in integers]


def projective_height(z):
    _, z0 = primitive(z)
    return max(map(abs, z0))


def determinant(matrix):
    a = [[F(x) for x in row] for row in matrix]
    answer = F(1)
    for col in range(len(a)):
        pivot = next((i for i in range(col, len(a)) if a[i][col]), None)
        if pivot is None:
            return F(0)
        if pivot != col:
            a[pivot], a[col] = a[col], a[pivot]
            answer = -answer
        value = a[col][col]
        answer *= value
        for i in range(col + 1, len(a)):
            if a[i][col]:
                scale = a[i][col] / value
                for j in range(col + 1, len(a)):
                    a[i][j] -= scale * a[col][j]
                a[i][col] = 0
    return answer


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b))


def monomial(gamma, e):
    return reduce(lambda a, b: a * b, (g**power for g, power in zip(gamma, e)), F(1))


def make_forms(polynomials, pivot, radius):
    h = len(pivot)
    box = list(product(range(-radius, radius + 1), repeat=h))
    box_set = set(box)
    support = set().union(*(poly.keys() for poly in polynomials))
    degree = max(abs(x) for e in support for x in e)
    shifts = [
        s
        for s in product(range(-radius - degree, radius + degree + 1), repeat=h)
        if all(add(s, e) in box_set for e in support)
    ]
    shifts.sort()
    block = [
        [polynomials[0].get(subtract(add(t, pivot), s), 0) for t in shifts]
        for s in shifts
    ]
    return box, shifts, block


def check_rows():
    cases = row_evaluations = full_determinants = 0
    coordinates = [F(5, 6), F(7, 4), F(-11, 9)]
    for h, rank, leading in product([1, 2], [1, 2, 3], [-2, 1, 3]):
        if h == 1:
            polynomials = [{(-1,): 2, (0,): -3, (1,): leading}]
            extras = [{(-2,): 7, (2,): -1}, {(0,): 4, (2,): 3}]
            pivot = (1,)
            gamma = [F(2, 3)]
        else:
            polynomials = [{(-1, 0): 1, (0, -1): -2, (0, 0): 3, (1, 0): leading}]
            extras = [{(-1, -1): -4, (1, 1): 5}, {(0, 1): 2, (1, -1): 7}]
            pivot = (1, 0)
            gamma = [F(2), F(3)]
        polynomials += extras[: rank - 1]
        support = set().union(*(poly.keys() for poly in polynomials))
        degree = max(abs(x) for e in support for x in e)
        radius = max(1, 2 * h * degree)
        box, shifts, block = make_forms(polynomials, pivot, radius)
        assert 2 * len(shifts) >= len(box)
        assert all(e <= pivot for e in polynomials[0])
        assert all(block[i][i] == leading for i in range(len(block)))
        assert all(not block[i][j] for i in range(len(block)) for j in range(i + 1, len(block)))
        assert determinant(block) == F(leading) ** len(shifts)

        slots = [(b, e) for b in range(rank) for e in box]
        values = {(b, e): coordinates[b] * monomial(gamma, e) for b, e in slots}
        polynomial_values = [sum((F(c) * monomial(gamma, e) for e, c in poly.items()), F(0)) for poly in polynomials]
        total = sum((polynomial_values[b] * coordinates[b] for b in range(rank)), F(0))
        expected_ratio = total / (coordinates[0] * monomial(gamma, pivot))
        for s in shifts:
            row_value = sum(
                (F(c) * values[b, add(s, e)] for b, poly in enumerate(polynomials) for e, c in poly.items()), F(0)
            )
            assert row_value == monomial(gamma, s) * total
            assert row_value / values[0, add(s, pivot)] == expected_ratio
            row_evaluations += 1

        product_before = reduce(lambda a, b: a * b, map(sproduct, values.values()), F(1))
        expected_product = reduce(lambda a, b: a * b, (sproduct(coordinates[b]) ** len(box) for b in range(rank)), F(1))
        assert product_before == expected_product
        assert product_before <= reduce(lambda a, b: a * b, (height(coordinates[b]) ** len(box) for b in range(rank)), 1)

        if h == 1:
            indices = {slot: i for i, slot in enumerate(slots)}
            matrix = [[F(int(i == j)) for j in range(len(slots))] for i in range(len(slots))]
            for s in shifts:
                row_index = indices[0, add(s, pivot)]
                matrix[row_index] = [F(0) for _ in slots]
                for b, poly in enumerate(polynomials):
                    for e, c in poly.items():
                        matrix[row_index][indices[b, add(s, e)]] += c
            assert determinant(matrix) == F(leading) ** len(shifts)
            full_determinants += 1
        cases += 1
    return {"laurent_presentations": cases, "shifted_row_evaluations": row_evaluations, "full_matrix_determinants": full_determinants}


def form_product(z):
    x, y = z
    return abs((x + y) * (2 * x - y)) * pnorm(x, 2) * pnorm(y, 2) * pnorm(x, 3) * pnorm(y, 3)


def check_normalization():
    cases = 0
    primitive_pairs = [(a, b) for a, b in product(range(-2, 3), repeat=2) if gcd(abs(a), abs(b)) == 1]
    for pair, numerator, denominator in product(primitive_pairs, [1, 5, 7, 35], [1, 2, 3, 6]):
        scalar = F(numerator, denominator)
        z = [scalar * a for a in pair]
        c, z0 = primitive(z)
        assert sproduct(c) >= 1
        assert projective_height(z) == max(map(abs, pair))
        assert form_product(z) == form_product(list(map(F, z0))) * sproduct(c) ** 2
        assert form_product(list(map(F, z0))) <= form_product(z)
        cases += 1
    return cases


def check_failure_controls():
    for k in range(1, 25):
        unstable = F(1) if k % 2 == 0 else F(2**k)
        assert (unstable - 1 == 0) == (k % 2 == 0)
        alternating = 1 if k % 2 == 0 else 2
        assert (alternating == 1) == (k % 2 == 0)
        assert (2**k + 1) - 2**k == 1
        if k % 4 == 2:
            assert (2**k + 1) % 5 == 0
    assert determinant([[1, 1], [1, 2]]) == 1

    polynomial = [{(-1,): 1, (0,): 1, (1,): 1}]
    _, bad_shifts, bad_block = make_forms(polynomial, (0,), 3)
    _, good_shifts, good_block = make_forms(polynomial, (1,), 3)
    assert len(bad_shifts) == len(good_shifts) == 5
    assert determinant(bad_block) == 0
    assert determinant(good_block) == 1

    for cutoff, k in product(range(1, 5), range(1, 9)):
        moving_clearer = F(2) ** (-cutoff * k)
        slope = F(2) ** (cutoff * k)
        assert moving_clearer * slope == 1
    assert sproduct(F(1, 5)) == F(1, 5) < 1
    return {
        "unstabilized_support_has_infinite_zero_subsequence": "explicit formula; finite controls k=1..24",
        "nonpersistent_independence": "two parity cases with determinant1",
        "nonunit_cancellation": "(2^k+1)-2^k=1; fixed-S violation on k=2 mod4",
        "interior_pivot_determinant": 0,
        "greatest_pivot_determinant": 1,
        "postcutoff_clearer_cancels_saving": "32 finite controls",
        "unrestricted_rational_normalization_factor": "1/5",
    }


def main():
    rows = check_rows()
    normalization = check_normalization()
    controls = check_failure_controls()
    receipt = {
        "status": "passed",
        "scope": "Finite algebraic interface controls only; not a verification of the Subspace Theorem, infinite subsequence arguments, or paper173's full theorem.",
        **rows,
        "s_integer_normalizations": normalization,
        "failure_controls": controls,
        "source": "https://rstation.ai/problems/collatz/papers/173/v1",
        "hashes": {name: sha256(((ROOT.parents[3] / "research_report/sections" / name) if name.endswith(".tex") else (ROOT / name)).read_bytes()).hexdigest() for name in ["SUBSPACE_AUDIT.md", "paper173_subspace.tex", "verify_subspace.py"]},
    }
    (ROOT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], **rows, "s_integer_normalizations": normalization}, sort_keys=True))


if __name__ == "__main__":
    main()
