#!/usr/bin/env python3
"""Exact finite controls for the uniform Round 1 classification.

No exhaustive statement in r follows from these controls; the proofs are
in NOTE.md. Print JSON, with an optional exact receipt file.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path


def v3(n: int) -> int:
    assert n != 0
    n, result = abs(n), 0
    while n % 3 == 0:
        n //= 3
        result += 1
    return result


def phase(start: int) -> tuple[int, int, int]:
    assert start > 0 and start % 2
    n, a, b = start, 0, 0
    while n % 2:
        n = (3 * n + 1) // 2
        a += 1
    while not n % 2:
        n //= 2
        b += 1
    return n, a, b


def check_inverse(L: int, K: int, a: int, b: int) -> bool:
    N, c = 2**L - 1, L + 1 - K
    D = 2 + ((L + 1) & -(L + 1)).bit_length() - 1
    W = (3 ** (L + 1) - 1) // 2**D
    Z = 2**c * 3**K - 1
    numerator = (Z << b) + 1
    assert numerator % 3**a == 0
    m = (numerator // 3**a << a) - 1
    h = a - K
    R = Fraction(2) ** (h + b + 1) / Fraction(3) ** h
    H = Fraction(2, 3) ** a * (2**b - 1)
    xi = 2 ** (b + 2) * 3**K - 2**K * (2**b - 1)
    assert m + 1 == R * 2**L - H
    assert R == Fraction(2) ** (a - K - 1) * xi / 3**a + H / 2
    assert (m < N) == (R < 1)
    assert phase(m) == (Z, a, b)
    assert phase(Z) == (W, c, D)
    assert Z - m == Fraction((3**a - 2 ** (a + b)) * m + 3**a - 2**a,
                            2 ** (a + b))
    return m < N


def run_checks() -> dict:
    checked = smaller = 0
    for L in range(3, 32, 2):
        for K in range(1, L + 1):
            Z = 2 ** (L + 1 - K) * 3**K - 1
            for b in range(1, 24):
                count = v3((Z << b) + 1)
                for a in range(1, min(count, L + 3) + 1):
                    smaller += check_inverse(L, K, a, b)
                    checked += 1
    # A nonresidual odd L with a high exact inverse valuation supplies
    # actual positive controls. The adjacent odd depths straddle R=1.
    controls = []
    for a in (9, 10, 11):
        contracts = check_inverse(2449, 1, a, 4)
        assert contracts == (a >= 10)
        controls.append({"L": 2449, "K": 1, "a": a, "b": 4,
                         "source_smaller": contracts})
    thresholds = []
    for r in range(1, 129):
        L = 2 * 3**r + 1
        D = 2 + ((L + 1) & -(L + 1)).bit_length() - 1
        assert D == (5 if r % 2 else 4)
        # Check the asserted exact ternary valuation without building 2^L.
        modulus = 3 ** (r + 2)
        residue = (pow(2, L - 1, modulus) - 1) % modulus
        assert v3(residue) == r + 1
        h = r + 2
        while 3**h <= 2 ** (h - 1) * 3 ** (r + 1):
            h += 1
        assert 3 ** (h - 1) <= 2 ** (h - 2) * 3 ** (r + 1)
        assert 3**h > 2 ** (h - 1) * 3 ** (r + 1)
        thresholds.append({"r": r, "minimum_surplus_h": h})
    return {"status": "passed", "local_integer_sources_checked": checked,
            "local_odd_L_range": [3, 31], "local_even_length_range": [1, 23],
            "local_smaller_sources": smaller,
            "additional_signed_slope_controls": controls,
            "residual_valuation_and_threshold_cases": len(thresholds),
            "exact_surplus_thresholds": thresholds,
            "uniform_no_two_phase_solution_claimed": False,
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
