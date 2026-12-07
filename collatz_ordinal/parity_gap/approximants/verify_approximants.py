#!/usr/bin/env python3
"""Exact finite controls for the proved 2-adic Padé exclusion."""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent


def tm(n: int) -> int:
    return n.bit_count() & 1


def word_offset(word: str) -> tuple[int, int, int]:
    p = s = beta = 0
    for bit in word:
        if bit == "1":
            beta = 3 * beta + (1 << p)
            s += 1
        p += 1
    return p, s, beta


def v2(n: int) -> int:
    assert n != 0
    return (abs(n) & -abs(n)).bit_length() - 1


def rational_mod(x: Fraction, precision: int) -> int:
    modulus = 1 << precision
    assert x.denominator & 1
    return x.numerator * pow(x.denominator, -1, modulus) % modulus


def product_mod(a: int, b: int, precision: int) -> int:
    """Infinite product mod 2^precision, dropping only factors equal to one there."""
    modulus = 1 << precision
    z = a * pow(b, -1, modulus) % modulus
    product = 1
    while z:
        product = product * (1 - z) % modulus
        z = z * z % modulus
    return product


def approximant(a: int, b: int, m: int) -> tuple[int, int]:
    n = 1 << m
    numerator = b**n - 2 * a**n
    for j in range(m):
        numerator *= b ** (1 << j) - a ** (1 << j)
    denominator = b ** (n - 1) * (b**n - a**n)
    return numerator, denominator


def coded_word(length: int, zero: str = "110", one: str = "1110") -> str:
    pieces = []
    size = n = 0
    while size < length:
        block = one if tm(n) else zero
        pieces.append(block)
        size += len(block)
        n += 1
    return "".join(pieces)[:length]


def parity_word(seed: int, length: int) -> str:
    bits = []
    for _ in range(length):
        bit = seed & 1
        bits.append(str(bit))
        seed = (3 * seed + 1) // 2 if bit else seed // 2
    return "".join(bits)


def main() -> None:
    offsets = {word: word_offset(word) for word in ("110", "1110", "1101110", "1110110")}
    assert offsets == {"110": (3, 2, 5), "1110": (4, 3, 19),
                       "1101110": (7, 5, 287), "1110110": (7, 5, 251)}

    degree = 1024
    coefficients = [1] + [0] * (degree - 1)
    shift = 1
    while shift < degree:
        for i in range(degree - 1, shift - 1, -1):
            coefficients[i] -= coefficients[i - shift]
        shift <<= 1
    assert coefficients == [1 - 2 * tm(n) for n in range(degree)]
    error_coefficients = [coefficients[0] - 1] + [x + 1 for x in coefficients[1:]]
    assert error_coefficients[:4] == [0, 0, 0, 2]
    assert all(c in (0, 2) for c in error_coefficients)

    errors = []
    for m in range(10):
        n = 1 << m
        precision = 21 * n + 12
        modulus = 1 << precision
        u, d = approximant(128, 243, m)
        q = u * pow(d, -1, modulus) % modulus
        product = product_mod(128, 243, precision)
        error = (product - q) % modulus
        assert v2(error) == 21 * n + 1
        xi = (rational_mod(Fraction(-269, 115), precision)
              - rational_mod(Fraction(2, 27), precision) * product) % modulus
        xi_m = rational_mod(Fraction(-7263 * d - 230 * u, 3105 * d), precision)
        assert v2((xi - xi_m) % modulus) == 21 * n + 2
        assert d & 1 and u & 1
        if m:
            assert 0 < u < d < 243 ** (2 * n)
        errors.append({"m": m, "N": n, "product_error_v2": v2(error),
                       "seed_error_v2": v2((xi - xi_m) % modulus),
                       "precision_bits": precision,
                       "denominator_bits": d.bit_length()})

    guards = []
    for length in (1, 7, 21, 64, 127, 512, 1024, 4096):
        modulus = 1 << length
        product = product_mod(128, 243, length)
        xi = (rational_mod(Fraction(-269, 115), length)
              - rational_mod(Fraction(2, 27), length) * product) % modulus
        word = coded_word(length)
        p, s, beta = word_offset(word)
        inverse_residue = -beta * pow(3**s, -1, modulus) % modulus
        assert xi == inverse_residue
        assert parity_word(xi, length) == word
        guards.append({"bits": length, "word_sha256": hashlib.sha256(word.encode()).hexdigest()})

    general = []
    for zero, one in (("110", "1110"), ("10", "1110"), ("10", "11110"), ("1", "10")):
        p, s, beta0 = word_offset(zero + one)
        _, _, beta1 = word_offset(one + zero)
        assert beta0 != beta1 and 2**p < 3**s and 2 ** (3 * p) > 3 ** (2 * s)
        length = 512
        modulus = 1 << length
        # The coefficients can have a power of two in the denominator.
        # Evaluate the numerator at one extra bit before dividing by two.
        extended = 1 << (length + 1)
        product = product_mod(2**p, 3**s, length + 1)
        twice_xi = (-(beta0 + beta1) * pow(3**s - 2**p, -1, extended)
                    - (beta0 - beta1) * pow(3**s, -1, extended) * product) % extended
        assert twice_xi % 2 == 0
        xi = twice_xi // 2
        word = coded_word(length, zero, one)
        _, odd, beta = word_offset(word)
        assert xi == -beta * pow(3**odd, -1, modulus) % modulus
        general.append({"zero_block": zero, "one_block": one, "p": p, "s": s,
                        "beta0": beta0, "beta1": beta1, "checked_bits": length})

    assert 2**21 > 243**2
    assert 3**12 < 2**20
    finite = []
    for r in range(1, 11):
        length = 2 * 3**r + 1
        c = 29 if r & 1 else 13
        h = (3 ** (length + 2) + c) // 64
        n = 8
        while 2 * n < length + 2:
            n <<= 1
        assert n < length + 2
        assert 21 * n + 3 < 21 * length + 45
        assert 21 * n + 2 >= 20 * n + 9
        m = n.bit_length() - 1
        u, d = approximant(128, 243, m)
        integer = 3105 * d * h + 7263 * d + 230 * u
        assert 0 < integer < 1 << (21 * n + 2)
        # Direct agreement is small in these examples; no whole long trace needed.
        actual = parity_word(h, 256)
        pattern = coded_word(256)
        mismatch = next(i for i, (x, y) in enumerate(zip(actual, pattern)) if x != y)
        finite.append({"r": r, "L": length, "N": n, "prefix_bound": 21 * n + 3,
                       "first_mismatch_zero_based": mismatch,
                       "cleared_numerator_bits": integer.bit_length()})

    receipt = {
        "schema": 1, "status": "passed", "arithmetic": "exact Python integers and fractions",
        "block_offsets": {key: list(value) for key, value in offsets.items()},
        "formal_product_coefficients": degree,
        "pade_error_controls": errors, "parity_guard_controls": guards,
        "paired_block_controls": general, "finite_overlap_controls": finite,
        "strict_base_comparisons": {"2^21": 2**21, "243^2": 243**2,
                                    "3^12": 3**12, "2^20": 2**20},
        "scope": "Controls of proved exact identities and inequalities; no all-tail odd-count theorem.",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    destination = HERE / "receipt.json"
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "receipt": str(destination),
                      "max_precision_bits": max(row["precision_bits"] for row in errors),
                      "max_guard_bits": max(row["bits"] for row in guards)}))


if __name__ == "__main__":
    main()
