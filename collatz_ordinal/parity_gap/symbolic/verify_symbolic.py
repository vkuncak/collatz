#!/usr/bin/env python3
"""Exact controls for the power-free expanding word and its dyadic seed."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path


def thue_morse(length: int) -> bytes:
    return bytes(i.bit_count() & 1 for i in range(length))


def encoded_control(length: int) -> bytes:
    return b"".join(bytes((1, 1, 1, 0)) if bit else bytes((1, 1, 0))
                    for bit in thue_morse(length))


def find_power(word: bytes, exponent: int) -> tuple[int, int] | None:
    """Search every possible period and position, without rolling hashes."""
    size = len(word)
    for period in range(1, size // exponent + 1):
        equal_run = 0
        for i in range(size - period):
            if word[i] == word[i + period]:
                equal_run += 1
                if equal_run >= (exponent - 1) * period:
                    start = i - (exponent - 1) * period + 1
                    return start, period
            else:
                equal_run = 0
    return None


def collatz(n: int) -> int:
    return (3 * n + 1) // 2 if n & 1 else n // 2


def parity_word(n: int, length: int) -> bytes:
    bits = []
    for _ in range(length):
        bits.append(n & 1)
        n = collatz(n)
    return bytes(bits)


def valuation_two(n: int) -> int:
    if not n:
        raise ValueError("finite valuation requested for zero")
    n = abs(n)
    return (n & -n).bit_length() - 1


def affine(word: bytes) -> tuple[int, int]:
    multiplier, offset = 1, 0
    for i, bit in enumerate(word):
        if bit:
            multiplier *= 3
            offset = 3 * offset + (1 << i)
    return multiplier, offset


def product_mod(precision: int) -> int:
    modulus = 1 << precision
    power = 128 * pow(243, -1, modulus) % modulus
    product = 1
    while power:
        product = product * (1 - power) % modulus
        power = power * power % modulus
    return product


def series_mod(precision: int) -> int:
    modulus = 1 << precision
    lam = 128 * pow(243, -1, modulus) % modulus
    total, power, j = 0, 1, 0
    while power:
        total = (total + (-1 if j.bit_count() & 1 else 1) * power) % modulus
        power = power * lam % modulus
        j += 1
    return total


def seed_mod(precision: int) -> int:
    modulus = 1 << precision
    return (-269 * pow(115, -1, modulus)
            - 2 * pow(27, -1, modulus) * product_mod(precision)) % modulus


def approximant(m: int) -> tuple[int, int, int]:
    n = 1 << m
    numerator_product = 1
    for j in range(m):
        exponent = 1 << j
        numerator_product *= 243**exponent - 128**exponent
    numerator = numerator_product * (243**n - 2 * 128**n)
    denominator = 243 ** (n - 1) * (243**n - 128**n)
    return n, numerator, denominator


def checkpoint_mod(u: int, precision: int, odd_branch: bool) -> int:
    """Independent base-three route to the canonical residual checkpoint."""
    r = 2 * u + int(odd_branch)
    modulus = 1 << (precision + 6)
    exponent_modulus = 1 << (precision + 4)
    inner = pow(3, r, 1 << (precision + 3))
    exponent = (2 * inner + 3) % exponent_modulus
    numerator = (pow(3, exponent, modulus) + (29 if odd_branch else 13)) % modulus
    assert numerator % 64 == 0
    return numerator // 64


def lift_prefix(word: bytes, odd_branch: bool) -> int:
    multiplier, offset = affine(word)
    modulus = 1 << len(word)
    target = -offset * pow(multiplier, -1, modulus) % modulus
    u = 0
    for q in range(len(word)):
        difference = checkpoint_mod(u, q + 1, odd_branch) - target
        u += ((difference >> q) & 1) << q
    assert checkpoint_mod(u, len(word), odd_branch) == target
    assert parity_word(target, len(word)) == word
    return u


def factors_of_eventually_periodic(prefix: bytes, period: bytes, length: int) -> set[bytes]:
    """All factors: every start before the period, then one whole period."""
    total = len(prefix) + len(period) + length
    sample = prefix + (period * ((total + len(period) - 1) // len(period)))
    return {sample[i:i + length] for i in range(len(prefix) + len(period))}


def complexity_controls() -> int:
    count = 0
    for a in range(5):
        for b in range(1, 5):
            for prefix_code in range(1 << a):
                prefix = bytes((prefix_code >> i) & 1 for i in range(a))
                for period_code in range(1 << b):
                    period = bytes((period_code >> i) & 1 for i in range(b))
                    for n in range(1, a + b + 1):
                        if len(factors_of_eventually_periodic(prefix, period, n)) > n:
                            continue
                        factor_sets = [factors_of_eventually_periodic(prefix, period, k)
                                       for k in range(n + 1)]
                        ell = next(k for k in range(n)
                                   if len(factor_sets[k]) == len(factor_sets[k + 1]))
                        extensions = {}
                        for factor in factor_sets[ell + 1]:
                            extensions.setdefault(factor[:-1], set()).add(factor[-1])
                        assert all(len(bits) == 1 for bits in extensions.values())
                        assert len(extensions) <= n
                        count += 1
    return count


def main() -> None:
    control_length = 2048
    control = thue_morse(control_length)
    word = encoded_control(control_length)
    assert len(word) == 7168
    assert find_power(control, 3) is None
    assert find_power(word, 4) is None
    assert word[1:13] == bytes((1, 0, 1, 1)) * 3
    assert max(len(run) for run in word.split(bytes((0,)))) == 3
    assert bytes((0, 0)) not in word

    odd_count = 0
    multiplier, denominator = 1, 1
    discrepancy_min, discrepancy_max = 0, 0
    for q, bit in enumerate(word, 1):
        odd_count += bit
        multiplier *= 3 if bit else 1
        denominator *= 2
        assert 3 * odd_count >= 2 * q
        assert multiplier > denominator
        discrepancy = 7 * odd_count - 5 * q
        discrepancy_min = min(discrepancy_min, discrepancy)
        discrepancy_max = max(discrepancy_max, discrepancy)

    A, B = bytes((1, 1, 0)), bytes((1, 1, 1, 0))
    assert affine(A) == (9, 5)
    assert affine(B) == (27, 19)
    assert affine(A + B) == (243, 287)
    assert affine(B + A) == (243, 251)

    generating_controls = []
    for precision in (8, 16, 32, 64, 128, 256, 512, 1024):
        assert product_mod(precision) == series_mod(precision)
        assert parity_word(seed_mod(precision), precision) == word[:precision]
        multiplier, offset = affine(word[:precision])
        assert (multiplier * seed_mod(precision) + offset) % (1 << precision) == 0
        generating_controls.append(precision)

    pade_controls = []
    assert (1 << 21) > 243**2
    for m in range(1, 8):
        n, numerator, denominator = approximant(m)
        assert 0 < numerator < denominator < 243**(2 * n)
        assert denominator & 1
        precision = 21 * n + 4
        modulus = 1 << precision
        approx = numerator * pow(denominator, -1, modulus) % modulus
        error = (product_mod(precision) - approx) % modulus
        assert valuation_two(error) == 21 * n + 1
        seed_approx = (-7263 * denominator - 230 * numerator) * pow(3105 * denominator, -1, modulus) % modulus
        seed_error = (seed_mod(precision) - seed_approx) % modulus
        assert valuation_two(seed_error) == 21 * n + 2
        pade_controls.append({"m": m, "N": n, "P_error_valuation": 21 * n + 1,
                              "seed_error_valuation": 21 * n + 2})

    lifts = []
    for length in (16, 32, 64, 128, 256):
        for odd_branch in (False, True):
            u = lift_prefix(word[:length], odd_branch)
            r = 2 * u + int(odd_branch)
            if r == 0:
                r += 1 << (length + 1)
            assert r > 0
            assert parity_word(checkpoint_mod(r // 2, length, odd_branch), length) == word[:length]
            lifts.append({"length": length, "odd_branch": odd_branch, "r": r,
                          "modulus": 1 << (length + 1)})

    complexities = []
    for n in range(1, 129):
        observed = len({word[i:i+n] for i in range(len(word)-n+1)})
        bound = 32 * ((n + 2) // 3 + 1)
        assert n + 1 <= observed <= bound
        if n in (1, 2, 4, 8, 16, 32, 64, 128):
            complexities.append({"length": n, "observed_factors": observed,
                                 "proved_global_upper_bound": bound})

    for b in range(1, 17):
        period_denominator = 1 << b
        assert Fraction(period_denominator - 1, period_denominator) ** period_denominator < Fraction(1, 2)

    directory = Path(__file__).resolve().parent
    receipt = {
        "status": "passed",
        "scope": "Symbolic power-free expansion, exact dyadic seed and approximants, finite actual lifts; no universal parity-balance claim.",
        "control_length": control_length,
        "encoded_length": len(word),
        "all_cube_periods_tested_in_control": len(control) // 3,
        "all_fourth_power_periods_tested_in_encoding": len(word) // 4,
        "explicit_cube": {"start": 1, "period": "1011", "copies": 3},
        "prefix_odd_discrepancy_7s_minus_5q": [discrepancy_min, discrepancy_max],
        "generating_function_and_seed_precision_controls": generating_controls,
        "pade_controls": pade_controls,
        "actual_residual_parameter_lifts": lifts,
        "observed_factor_complexities": complexities,
        "eventually_periodic_complexity_controls": complexity_controls(),
        "control_sha256": hashlib.sha256(control).hexdigest(),
        "encoded_word_sha256": hashlib.sha256(word).hexdigest(),
        "sha256": {name: hashlib.sha256((directory / name).read_bytes()).hexdigest()
                   for name in ("SYMBOLIC.md", "verify_symbolic.py")},
    }
    (directory / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: receipt[key] for key in
                     ("status", "control_length", "encoded_length",
                      "all_cube_periods_tested_in_control", "all_fourth_power_periods_tested_in_encoding",
                      "eventually_periodic_complexity_controls")}, indent=2))


if __name__ == "__main__":
    main()
