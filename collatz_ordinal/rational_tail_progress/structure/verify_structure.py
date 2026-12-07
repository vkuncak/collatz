#!/usr/bin/env python3
"""Exact finite controls for the ordinary proofs in RESULTS.md."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


def words(limit, empty=False):
    return [tuple(w) for n in range(0 if empty else 1, limit + 1)
            for w in product((0, 1), repeat=n)]


def affine(word):
    beta = s = 0
    for j, bit in enumerate(word):
        if bit:
            beta = 3 * beta + 2 ** j
            s += 1
    assert 0 <= beta <= 3 ** len(word) - 2 ** len(word)
    return s, beta


def periodic_seed(prefix, period):
    assert period
    a, bu = affine(prefix)
    s, bv = affine(period)
    d = 2 ** len(period) - 3 ** s
    D = 3 ** a * d
    Z = 2 ** len(prefix) * bv - bu * d
    assert D % 2 and D != 0
    assert max(abs(Z), abs(D)) < 3 ** (len(prefix) + len(period))
    return Z, D


def rational_parity(x, count):
    answer = []
    for _ in range(count):
        assert x.denominator % 2
        bit = x.numerator % 2
        answer.append(bit)
        x = (3 * x + 1) / 2 if bit else x / 2
    return tuple(answer)


def primitive_root(word):
    for p in range(1, len(word) + 1):
        if len(word) % p == 0 and word == word[:p] * (len(word) // p):
            return word[:p]
    raise AssertionError


def mechanical_word(m, complement, intercept, count):
    # alpha=(sqrt(m*m+4)-m)/2, or its complement. Every floor
    # is obtained with integer square roots, with no floating point.
    num, den = intercept.numerator, intercept.denominator
    sign, tau = (-1, m + 2) if complement else (1, -m)

    def level(n):
        radical = isqrt((den * n) ** 2 * (m * m + 4))
        if sign < 0:
            radical = -radical - (n != 0)
        return (radical + den * n * tau + 2 * num) // (2 * den)

    levels = [level(n) for n in range(count + 1)]
    word = tuple(b - a for a, b in zip(levels, levels[1:]))
    assert set(word) <= {0, 1}
    return word


def run():
    counts = {}
    prefix_period_cases = 0
    for prefix in words(4, empty=True):
        for period in words(5):
            Z, D = periodic_seed(prefix, period)
            expected = prefix + 5 * period
            assert rational_parity(Fraction(Z, D), len(expected)) == expected
            prefix_period_cases += 1
    counts['prefix_period_height_and_guard_cases'] = prefix_period_cases

    commutation_cases = commuting_cases = 0
    tm = tuple(n.bit_count() % 2 for n in range(16))
    for U in words(5):
        for V in words(5):
            equal_offsets = affine(U + V)[1] == affine(V + U)[1]
            commute = U + V == V + U
            assert equal_offsets == commute
            assert commute == (primitive_root(U) == primitive_root(V))
            if commute:
                coded = sum((V if bit else U for bit in tm), ())
                Z, D = periodic_seed((), primitive_root(U))
                assert rational_parity(Fraction(Z, D), len(coded)) == coded
                commuting_cases += 1
            commutation_cases += 1
    counts['commutation_cases'] = commutation_cases
    counts['commuting_rational_guard_cases'] = commuting_cases

    repeat_cases = equality_cases = 0
    for denominator in (1, 3, 5, 7, 9):
        for numerator in range(-31, 32):
            x = Fraction(numerator, denominator)
            A, B = x.numerator, x.denominator
            word = rational_parity(x, 96)
            for n in range(1, 13):
                seen = {}
                for j in range(49):
                    factor = word[j:j+n]
                    if factor in seen:
                        i = seen[factor]
                        prefix, period = word[:i], word[i:j]
                        q = j + n
                        expected = (prefix + period * ((q - i + len(period) - 1)
                                                     // len(period)))[:q]
                        assert word[:q] == expected
                        Z, D = periodic_seed(prefix, period)
                        delta = A * D - B * Z
                        assert delta % 2 ** q == 0
                        if delta:
                            assert 2 ** q <= abs(delta) < (abs(A) + B) * 3 ** j
                        else:
                            equality_cases += 1
                        repeat_cases += 1
                        break
                    seen[factor] = j
    counts['repeated_factor_agreement_cases'] = repeat_cases
    counts['rational_equality_cases'] = equality_cases

    mechanical_cases = 0
    for m in (1, 2, 3, 5, 10):
        for complement in (False, True):
            for intercept in (Fraction(0), Fraction(1, 7),
                              Fraction(1, 2), Fraction(6, 7)):
                word = mechanical_word(m, complement, intercept, 2048)
                for n in (1, 2, 3, 4, 7, 16, 31, 64, 127):
                    factors = {word[j:j+n] for j in range(len(word) - n + 1)}
                    assert len(factors) <= n + 1
                    mechanical_cases += 1
    counts['exact_quadratic_mechanical_complexity_cases'] = mechanical_cases

    for r in range(1, 9):
        L = 2 * 3 ** r + 1
        c = 29 if r % 2 else 13
        H, rem = divmod(3 ** (L + 2) + c, 64)
        assert rem == 0
        assert 32 * (H + 1) < 3 ** (L + 2)
        assert (H + 1) * 3 ** (4 * L) < 2 ** (8 * L - 1)
    assert 3 ** 5 < 2 ** 8 and 9 < 16
    assert 3 * (2 ** 163 - 1) > 2 ** 14 * (4 * 163) ** 15
    assert 164 ** 15 < 2 * 163 ** 15
    old_path = REPO / 'collatz_ordinal/actual_parity/computation/receipt.json'
    old = json.loads(old_path.read_text())
    small = [case for case in old['cases'] if case['r'] in (1, 2, 3)]
    assert len(small) == 3
    for case in small:
        assert case['descent']['found']
        assert case['descent']['step'] <= 5 * case['L'] + 6
    counts['residual_height_cases'] = 8
    counts['stored_small_descent_cases'] = 3
    return {
        'schema_version': 1,
        'status': 'passed',
        'scope': 'Exact finite controls for separately supplied ordinary proofs',
        'counts': counts,
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'results_sha256': sha256((HERE / 'RESULTS.md').read_bytes()).hexdigest(),
        'dependencies': {
            str(old_path.relative_to(REPO)): sha256(old_path.read_bytes()).hexdigest()
        },
        'universal_residual_descent_proved': False,
        'transcendence_claimed': False,
    }


if __name__ == '__main__':
    result = run()
    (HERE / 'receipt.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
