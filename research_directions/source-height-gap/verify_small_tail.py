#!/usr/bin/env python3
"""Finite exact controls for SMALL_TAIL_AND_CARRY.md; no asymptotic test."""

from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import hashlib
import json


def compositions(n, s):
    for cuts in combinations(range(1, s), n - 1):
        positions = (0,) + cuts + (s,)
        yield tuple(positions[j + 1] - positions[j] for j in range(n))


def forward_data(a):
    b, total = 0, 0
    for v in a:
        b = 3 * b + (1 << total)
        total += v
    return b, total, Fraction(b, 1 << total)


def reversed_offset(a):
    total, g, power = 0, Fraction(0), 1
    for v in a:
        total += v
        g += Fraction(power, 1 << total)
        power *= 3
    return g


@lru_cache(None)
def sorted_offsets(n, s):
    return sorted(forward_data(a)[2] for a in compositions(n, s))


identity_cases = 0
word_reversal_cases = 0
for n in range(2, 8):
    for s in range(n, 15):
        values = sorted_offsets(n, s)
        assert len(values) == comb(s - 1, n - 1)
        for a in compositions(n, s):
            assert forward_data(a)[2] == reversed_offset(a[::-1])
            word_reversal_cases += 1
        for q in range(s - n + 1):
            shortened = sorted_offsets(n, s - q)
            ratio = Fraction(comb(s - q - 1, n - 1), comb(s - 1, n - 1))
            product = Fraction(1)
            for i in range(q):
                product *= Fraction(s - n - i, s - 1 - i)
            assert ratio == product
            for x in (Fraction(1, 2), Fraction(3, 4), Fraction(1)):
                left = bisect_right(values, x / (1 << q))
                right = bisect_right(shortened, x)
                assert left == right, (n, s, q, x, left, right)
                identity_cases += 1


coding_prefixes = 0
seeds = sorted({Fraction(j, 257) for j in range(515)} | {
    Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2),
    Fraction(1, 3), Fraction(2, 3), Fraction(4, 5),
})
for original in seeds:
    x = original
    slope, shift, ones = Fraction(1), Fraction(0), 0
    for length in range(1, 129):
        if x < Fraction(1, 2):
            digit = 0
            x *= 2
            slope /= 2
        else:
            digit = 1
            x = (2 * x - 1) / 3
            shift += slope / 2
            slope *= Fraction(3, 2)
            ones += 1
        assert 0 <= x <= 1
        assert original == shift + slope * x
        assert slope == Fraction(3**ones, 2**length)
        allowance = 3 if original <= 1 else 6
        assert 3 * ones <= length + allowance
        coding_prefixes += 1


carry_cases = 0
for n in range(1, 6):
    for s in range(n, 11):
        period = 1 << (s + 1)
        inverse = pow(3**n, -1, period)
        for a in compositions(n, s):
            b, _, f = forward_data(a)
            representative = (inverse * ((1 << s) - b)) % period
            assert representative > 0 and representative % 2 == 1
            for lift in range(3):
                source = representative + lift * period
                leading = Fraction(3**n * source, 1 << s)
                next_odd = 2 * ((leading + 1) // 2) + 1
                delta = next_odd - leading
                assert 0 < delta < 2
                carry = (f - delta) / 2
                assert carry.denominator == 1 and carry >= 0
                y, starts = source, []
                for valuation in a:
                    starts.append(y)
                    numerator = 3 * y + 1
                    exact_v = (numerator & -numerator).bit_length() - 1
                    assert exact_v == valuation
                    y = numerator >> valuation
                assert y == next_odd + 2 * carry
                threshold = min(starts)
                upper = leading * ((1 + Fraction(1, 3 * threshold)) ** n - 1)
                assert 0 < f <= upper
                carry_cases += 1


here = Path(__file__).resolve().parent
receipt = {
    "status": "passed",
    "scope": "Finite exact identities only; no uniform theorem or actual residual descent inferred.",
    "finite_lower_tail_count_cases": identity_cases,
    "word_reversal_cases": word_reversal_cases,
    "lower_tail_ranges": {"n": [2, 7], "s_max": 14,
                          "q": "0 through s-n", "x": ["1/2", "3/4", "1"]},
    "greedy_rational_seed_count": len(seeds),
    "greedy_prefix_checks": coding_prefixes,
    "greedy_depth": 128,
    "exact_terminal_carry_cases": carry_cases,
    "carry_ranges": {"n": [1, 5], "s_max": 10, "source_period_lifts": [0, 1, 2]},
    "source_sha256": {
        name: hashlib.sha256((here / name).read_bytes()).hexdigest()
        for name in ["SMALL_TAIL_AND_CARRY.md", "verify_small_tail.py"]
    },
}
(here / "small_tail_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
