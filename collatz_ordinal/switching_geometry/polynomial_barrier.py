"""Construct collisions for any finite family of polynomial 2-adic valuations.

This is a general obstruction to specified stepwise rankings, not a
termination result and not an obstruction to checkpoint/history measures.
All loops have explicit bounds from the supplied finite polynomials.
"""
from __future__ import annotations

from typing import Sequence

from collatz_ordinal.arithmetic.certificates import shortcut

Polynomial = tuple[int, ...]  # Increasing powers; trailing zeros removed.


def valuation_two(value: int) -> int:
    if type(value) is not int or value == 0:
        raise ValueError("a nonzero integer is required")
    value = abs(value)
    return (value & -value).bit_length() - 1


def polynomial(coefficients: Sequence[int]) -> Polynomial:
    if not isinstance(coefficients, (tuple, list)) or not coefficients:
        raise ValueError("a nonempty finite coefficient list is required")
    if any(type(c) is not int for c in coefficients):
        raise ValueError("coefficients must be integers")
    result = list(coefficients)
    while result and result[-1] == 0:
        result.pop()
    if not result:
        raise ValueError("the zero polynomial is excluded")
    return tuple(result)


def evaluate(coefficients: Polynomial, n: int) -> int:
    value = 0
    for coefficient in reversed(coefficients):
        value = value * n + coefficient
    return value


def cleared_value(coefficients: Polynomial, b: int, delta: int) -> int:
    """delta**degree * f(-b/delta), computed over integers."""
    degree = len(coefficients) - 1
    return sum(c * (-b) ** j * delta ** (degree - j)
               for j, c in enumerate(coefficients))


def features(n: int, polynomials: Sequence[Polynomial], residue_bits: int) -> dict:
    if type(n) is not int or n < 2:
        raise ValueError("a positive nonterminal integer is required")
    if type(residue_bits) is not int or residue_bits < 0:
        raise ValueError("residue_bits must be a nonnegative integer")
    values = [evaluate(f, n) for f in polynomials]
    return {
        "bit_length": n.bit_length(),
        "residue": n % (1 << residue_bits),
        "valuations": [valuation_two(value) for value in values],
    }


def construct_collision(coefficients: Sequence[Sequence[int]],
                        residue_bits: int = 0) -> dict:
    """An expanding Collatz segment with exactly identical endpoint features.

    Features are bit length, a fixed low-bit residue, and valuations of the
    supplied polynomials. The construction is uniform in that finite list.
    """
    if not isinstance(coefficients, (tuple, list)):
        raise ValueError("supply a finite list of polynomials")
    polynomials = tuple(polynomial(f) for f in coefficients)
    if type(residue_bits) is not int or residue_bits < 0:
        raise ValueError("residue_bits must be a nonnegative integer")
    degree_sum = sum(len(f) - 1 for f in polynomials)
    for h in range(2, degree_sum + 3):
        multiplier = 3 ** h
        length = multiplier.bit_length() - 1
        denominator = 1 << length
        offset = multiplier - (1 << h)
        delta = multiplier - denominator
        constants = [cleared_value(f, offset, delta) for f in polynomials]
        if all(constants):
            break
    else:
        raise AssertionError("finite polynomial root-avoidance bound failed")
    assert h < length and denominator < multiplier < 2 * denominator
    largest_valuation = max((valuation_two(j) for j in constants), default=-1)
    precision = length + max(residue_bits, largest_valuation + 1, 1)
    modulus = 1 << precision
    residue = (-offset * pow(delta, -1, modulus)) % modulus
    # X > multiplier*2^precision+offset guarantees room in one binary band.
    binary_length = (multiplier * modulus + offset).bit_length() + 1
    lower = 1 << (binary_length - 1)
    start = lower + (residue - lower) % modulus
    numerator = multiplier * start + offset
    endpoint, remainder = divmod(numerator, denominator)
    assert remainder == 0
    word = "1" * h + "0" * (length - h)
    path = [start]
    for expected in word:
        n = path[-1]
        assert n > 1 and n % 2 == int(expected)
        path.append(shortcut(n))
    assert path[-1] == endpoint
    before = features(start, polynomials, residue_bits)
    after = features(endpoint, polynomials, residue_bits)
    assert before == after and 1 < start < endpoint
    assert start.bit_length() == binary_length
    return {
        "polynomials": [list(f) for f in polynomials],
        "residue_bits": residue_bits,
        "start": start,
        "endpoint": endpoint,
        "word": word,
        "path": path,
        "common_features": before,
        "construction": {
            "degree_sum": degree_sum, "chosen_h": h, "length": length,
            "multiplier": multiplier, "denominator": denominator,
            "offset": offset, "delta": delta, "precision": precision,
            "residue": residue, "binary_length": binary_length,
            "cleared_polynomial_values": constants,
        },
    }


def check_collision(data: dict) -> bool:
    """Independently check a finite witness, without trusting its construction."""
    try:
        polynomials = [polynomial(f) for f in data["polynomials"]]
        r, n, endpoint, word = (data["residue_bits"], data["start"],
                               data["endpoint"], data["word"])
        if type(n) is not int or type(endpoint) is not int or not 1 < n < endpoint:
            return False
        if type(word) is not str or not word or set(word) - {"0", "1"}:
            return False
        path = [n]
        for symbol in word:
            current = path[-1]
            if current <= 1 or current % 2 != int(symbol):
                return False
            # A separate explicit arithmetic expression checks the path.
            path.append(current // 2 if current % 2 == 0 else (3 * current + 1) // 2)
        if path[-1] != endpoint or data["path"] != path:
            return False
        before = features(n, polynomials, r)
        after = features(endpoint, polynomials, r)
        return before == after == data["common_features"]
    except (ValueError, TypeError, KeyError):
        return False
