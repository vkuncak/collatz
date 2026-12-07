#!/usr/bin/env python3
"""Exact finite controls only; no infinite-orbit or Diophantine theorem test."""

from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
import json


def valuation(value, prime):
    if value == 0:
        raise ValueError("zero has infinite valuation")
    value = abs(value)
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def padic(value, prime):
    value = Fraction(value)
    if value == 0:
        return Fraction(0)
    exponent = valuation(value.numerator, prime) - valuation(value.denominator, prime)
    return Fraction(prime) ** (-exponent)


def center(word):
    numerator = 0
    total = 0
    for a in word:
        numerator = 3 * numerator + 2**total
        total += a
    return Fraction(numerator, 3 ** len(word) - 2**total)


def orbit_prefix(start, depth):
    states = [start]
    exponents = []
    sums = [0]
    numerators = [0]
    for _ in range(depth):
        value = 3 * states[-1] + 1
        a = valuation(value, 2)
        exponents.append(a)
        numerators.append(3 * numerators[-1] + 2 ** sums[-1])
        sums.append(sums[-1] + a)
        states.append(value // 2**a)
    return states, exponents, sums, numerators


def check_periodic_centers():
    words = [word for length in range(1, 4) for word in product(range(1, 4), repeat=length)]
    cases = product_cases = block_cases = agreement_cases = general_center_unit_cases = 0
    gamma = Fraction(11, 7)  # An explicit finite proxy, not a hypothetical real limit.
    for start in range(1, 400, 2):
        states, actual, sums, numerators = orbit_prefix(start, 22)
        for n in range(16):
            y, s, a_num = states[n], sums[n], numerators[n]
            assert Fraction(2**s * y, 3**n) == start + Fraction(a_num, 3**n)
            for word in words:
                c = center(word)
                u, d = c.numerator, c.denominator
                assert u % 2 and d % 2 and u % 3 and d % 3
                shifted = d * y + u
                if not shifted:
                    continue
                e = valuation(shifted, 2)
                v = valuation(shifted, 3)
                tau = min(n, v)
                numerator = d * a_num + u * 2**s
                assert gcd(abs(numerator), d * 3**n) == 3**tau
                r = Fraction(numerator, d * 3**n)
                p, q = r.numerator, r.denominator
                assert q == d * 3 ** (n - tau)
                assert padic(r + start, 2) == Fraction(1, 2 ** (s + e))
                assert r + start == Fraction(2**s, 3**n) * (y + c)
                cases += 1
                if c > 1:
                    next_y = states[n + 1]
                    step_a = actual[n]
                    constant = 3 * u - d
                    terms = (
                        Fraction(3 * shifted, constant),
                        Fraction(u * 2**step_a, constant),
                        Fraction(-2**step_a * (d * next_y + u), constant),
                    )
                    assert sum(terms) == 1
                    for mask in range(1, 8):
                        assert sum(terms[j] for j in range(3) if mask & (1 << j)) != 0
                    general_center_unit_cases += 1
                if n > tau:
                    error = abs(gamma - r)
                    local_product = abs(p - gamma * q) * q
                    local_product *= padic(p + start * q, 2) * padic(q, 2)
                    local_product *= padic(p, 3) * padic(q, 3)
                    with_fixed_extra_primes = local_product / d
                    expected = q * error / 2 ** (s + e)
                    assert with_fixed_extra_primes == expected
                    cofactor = abs(shifted) // (2**e * 3**v)
                    assert gcd(cofactor, 6) == 1
                    assert expected == cofactor * error / abs(r + start)
                    product_cases += 1
                length, block_sum = len(word), sum(word)
                for copies in (1, 2):
                    agrees = tuple(actual[n : n + copies * length]) == word * copies
                    assert agrees == (e >= copies * block_sum + 1)
                    agreement_cases += 1
                if tuple(actual[n : n + length]) == word:
                    end = n + length
                    shifted_end = d * states[end] + u
                    assert states[end] + c == Fraction(3**length, 2**block_sum) * (y + c)
                    end_r = Fraction(numerators[end], 3**end) + c * Fraction(2 ** sums[end], 3**end)
                    assert end_r == r
                    assert valuation(shifted_end, 2) == e - block_sum
                    assert valuation(shifted_end, 3) == v + length
                    block_cases += 1
    return {
        "starts": {"positive_odd_below": 400},
        "positions": "0 through 15",
        "reference_blocks": {"length": "1 through 3", "valuations": "1 through 3", "count": len(words)},
        "cancellation_and_precision_cases": cases,
        "six_form_product_cases": product_cases,
        "actual_periodic_block_cases": block_cases,
        "exact_agreement_cases": agreement_cases,
        "positive_center_unit_reduction_cases": general_center_unit_cases,
    }


def check_pade_counterexample():
    b = [1, 2, 4, 16, 128, 256, 512, 1024]
    q = [2, -1, 12, -144]
    p = [2, 3, 18, -92]
    residual = []
    for k in range(8):
        coefficient = sum(q[j] * b[k - j] for j in range(min(k, 3) + 1))
        if k < len(p):
            coefficient -= p[k]
        residual.append(coefficient)
    assert residual == [0] * 7 + [-13824]
    z = Fraction(1, 3)
    value = sum(b[k] * z**k for k in range(6)) + b[6] * z**6 / (1 - 2 * z)
    numerator = sum(p[k] * z**k for k in range(4))
    denominator = sum(q[k] * z**k for k in range(4))
    approximant = numerator / denominator
    error = value - approximant
    raw_error = value - sum(b[k] * z**k for k in range(7))
    assert value == Fraction(67, 9)
    assert approximant == Fraction(-43, 63)
    assert error == Fraction(512, 63)
    assert raw_error == Fraction(1024, 729)
    assert padic(error, 2) == Fraction(1, 2**9)
    assert padic(raw_error, 2) == Fraction(1, 2**10)
    states, actual, sums, numerators = orbit_prefix(263, 7)
    assert actual == [1, 1, 2, 3, 1, 1, 2]
    assert states == [263, 395, 593, 445, 167, 251, 377, 283]
    actual_value = -3 * 263
    actual_pade_error = actual_value - approximant
    actual_raw_error = actual_value - sum(b[k] * z**k for k in range(7))
    assert actual_pade_error == Fraction(-49664, 63)
    assert actual_raw_error == Fraction(-579584, 729)
    assert padic(actual_pade_error, 2) == Fraction(1, 2**9)
    assert padic(actual_raw_error, 2) == Fraction(1, 2**11)
    return {
        "formal_order": 7,
        "pade_value": str(approximant),
        "real_and_dyadic_series_value": str(value),
        "pade_error": str(error),
        "pade_error_v2": 9,
        "raw_error": str(raw_error),
        "raw_error_v2": 10,
        "scope": "A positive valuation code with eventual ones, not a positive integer divergent orbit.",
        "actual_positive_source_control": {
            "source": 263,
            "states": states,
            "valuations": actual,
            "dyadic_series_value": actual_value,
            "pade_error": str(actual_pade_error),
            "pade_error_v2": 9,
            "raw_error": str(actual_raw_error),
            "raw_error_v2": 11,
            "scope": "Dyadic precision only. This source reaches the known cycle, so its infinite real series diverges.",
        },
    }


def main():
    receipt = {
        "status": "passed",
        "scope": "Exact finite identities. Does not test existence of an infinite nonrepeating orbit, asymptotic claims, or the Subspace Theorem.",
        "periodic_centers": check_periodic_centers(),
        "pade_counterexample": check_pade_counterexample(),
    }
    destination = Path(__file__).with_name("series_approximants_receipt.json")
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
