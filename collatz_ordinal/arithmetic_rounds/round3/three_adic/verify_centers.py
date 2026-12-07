#!/usr/bin/env python3
"""Independent finite modular controls for the Round 3 3-adic proofs."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


def v3(n: int) -> int:
    assert n != 0
    n, valuation = abs(n), 0
    while n % 3 == 0:
        n //= 3
        valuation += 1
    return valuation


def logarithmic_center(numerator: int, denominator: int,
                       digits: int) -> int:
    """Return y mod 3^digits with 4^y*(numerator/denominator)=1.

    The defining equality is imposed modulo 3^(digits+1), and both
    numerator and denominator must be units with quotient 1 modulo 3.
    This uses exact finite exponent lifting, not a logarithm routine.
    """
    assert digits >= 0 and numerator % 3 and denominator % 3
    assert (numerator - denominator) % 3 == 0
    residue, period, modulus = 0, 1, 3
    for _ in range(digits):
        modulus *= 3
        lifts = [residue + digit * period for digit in range(3)
                 if (pow(4, residue + digit * period, modulus) * numerator
                     - denominator) % modulus == 0]
        assert len(lifts) == 1
        residue = lifts[0]
        period *= 3
    assert 0 <= residue < 3**digits
    assert (pow(4, residue, modulus) * numerator - denominator) % modulus == 0
    return residue


def center(K: int, digits: int, r: int | None = None) -> int:
    modulus = 3 ** (digits + 1)
    denominator = 2**K
    q = 1 if r is None else pow(4, 3**r, modulus)
    numerator = (denominator - 4 * 3**K * q) % modulus
    return logarithmic_center(numerator, denominator, digits)


def run_checks() -> dict:
    cases = 0
    shallow_survivors = []
    for r in range(1, 25):
        M = 3**r
        for K in range(1, r + 1):
            precision = K + r + 2
            modulus = 3**precision
            base = center(K, precision)
            moved = center(K, precision, r)
            assert v3(base) == K - 1
            assert v3(moved) == K - 1
            delta = (moved - base) % modulus
            assert v3(delta) == K + r
            assert delta // 3 ** (K + r) % 3 == (-1) ** K % 3
            y = base % M
            assert 0 < y < M
            tail = (base - y) % modulus
            digit_filter = (tail != 0 and v3(tail) == K + r
                            and tail // 3 ** (K + r) % 3 == (-1) ** (K + 1) % 3)
            exponent_filter = moved % 3 ** (K + r + 1) == y
            assert digit_filter == exponent_filter
            b, c, a = 2 * y, 2 * M + 2 - K, K + r + 2
            inverse_modulus = 3**a
            numerator = (3**K * pow(2, b + c, inverse_modulus)
                         - pow(2, b, inverse_modulus) + 1) % inverse_modulus
            assert (numerator == 0) == digit_filter
            if digit_filter:
                shallow_survivors.append({"r": r, "K": K, "b": b,
                                          "divisibility_depth": a})
            cases += 1

    rational_controls = 0
    for r in range(2, 65):
        residue = center(2, r)
        assert residue == (3**r - 3) // 2
        # -3/2 minus the truncation equals -3^r/2 exactly.
        assert -3 - 2 * residue == -3**r
        rational_controls += 1

    elementary_cases = 0
    maxima = []
    for r in range(2, 9):
        M = 3**r
        modulus = 3 ** (r + 4)
        Z = (9 * pow(4, M, modulus) - 1) % modulus
        maximum = 0
        for b in range(2, 2 * M, 2):
            residue = (pow(2, b, modulus) * Z + 1) % modulus
            assert residue != 0
            actual = v3(residue)
            expected = 1 + v3(b + 3)
            assert actual == expected <= r + 1
            maximum = max(maximum, actual)
            elementary_cases += 1
        assert maximum == r + 1
        b = M - 3
        assert b > 0 and not b % 2
        assert v3((pow(2, b, modulus) * Z + 1) % modulus) == maximum
        maxima.append({"r": r, "maximum_first_odd_depth": maximum,
                       "maximizing_even_length": b,
                       "required_first_odd_depth_at_least": r + 4})

    return {"status": "passed", "center_and_tail_cases": cases,
            "center_control_r_range": [1, 24],
            "shallow_filter_survivors": shallow_survivors,
            "rational_K2_truncation_controls": rational_controls,
            "rational_K2_control_r_range": [2, 64],
            "elementary_K2_even_exponents_checked": elementary_cases,
            "elementary_K2_control_r_range": [2, 8],
            "elementary_K2_maxima": maxima,
            "uniform_K2_exclusion_proved_in_note": True,
            "uniform_all_K_absence_claimed": False,
            "new_lean_proof_claimed": False}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    receipt = run_checks()
    receipt["source_sha256"] = {
        name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
        for name in ("NOTE.md", Path(__file__).name)}
    text = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
