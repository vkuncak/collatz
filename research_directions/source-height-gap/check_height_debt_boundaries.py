#!/usr/bin/env python3
"""Exact audit of the explicit boundary examples in the companion note.

This does not test or establish the general analytic inequalities; those have
short deterministic proofs. It checks the actual residual example and the
arbitrarily-large-source mean-two boundary identities with integer arithmetic.
"""

from math import comb
from fractions import Fraction
from pathlib import Path
import json


def valuation(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def numerator(word):
    B, S = 0, 0
    for a in word:
        B = 3 * B + 2**S
        S += a
    return B, S


def representative(word):
    B, S = numerator(word)
    P = 2**(S + 1)
    return (2**S - B) * pow(3**len(word), -1, P) % P


L, N, H = 19, 2**19 - 1, (3**21 + 13) // 64
assert N == 524287 and H == 163443019 and valuation(H) == 0
x = N
observed_prefix = []
for _ in range(L + 6):
    observed_prefix.append(x % 2)
    x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
assert observed_prefix == [1] * L + [0, 1, 0, 0, 1, 0]
assert x == H
word, endpoints = [], []
for _ in range(3):
    t = 3 * x + 1
    a = valuation(t)
    x = t // 2**a
    word.append(a)
    endpoints.append(x)
assert word == [1, 2, 5]
assert endpoints == [245164529, 183873397, 17238131]
assert all(y > N for y in endpoints) and endpoints[-1] < H
B, S = numerator(word)
assert (B, S) == (23, 8)
assert 256 * endpoints[-1] == 27 * H + 23
assert 27 * H > 256 * N

count = 0
for k in range(2, 102, 2):
    y0 = (2**k - 1) // 3
    assert 3 * y0 + 1 == 2**k
    n, s, h = k, 3 * k - 2, k - 1
    a = [k] + [2] * (k - 1)
    assert y0.bit_length() == h and 2 * h < s + 1
    assert representative(a) == y0
    c, m, u = h, n, s - h + 1
    adjusted = [a[0] - c + 1] + a[1:]
    assert adjusted == [2] * k and u == 2 * m
    zeta = (Fraction(3 * y0 + 1, 2**(c - 1)) - 1) / 3
    assert zeta == 1 and representative(adjusted) == 1
    M0 = comb(u - 1, m - 1)
    discrepancy = Fraction(1, M0) - Fraction(1, 2**u)
    assert discrepancy >= Fraction(1, 2 * M0)
    count += 1

assert 129**4 < 2 * 127**4
assert 3**25 < 2**40
for ell in range(7, 201):
    assert 17 * ell < 3 * (2**ell - 1)

receipt = {
    'status': 'passed',
    'residual_example': {'r': 2, 'L': L, 'N': N, 'y0': H,
                         'actual_valuations': word, 'odd_endpoints': endpoints,
                         'total': S, 'offset_numerator': B},
    'mean_two_height_examples': count,
    'example_even_k_range': [2, 100],
    'scope': 'Exact boundary identities only; no uniform residual descent is claimed.'
}
Path(__file__).with_name('height_debt_boundary_receipt.json').write_text(
    json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
