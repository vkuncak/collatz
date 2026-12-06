#!/usr/bin/env python3
"""Finite exact controls for the algebraic-band Yu specialization.

The uniform theorem is proved in RESULTS.md; no external theorem is
claimed to follow from these finite arithmetic controls.
"""

from __future__ import annotations

import argparse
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


def cofactors(j: int) -> list[int]:
    return [u for u in range(1, 9 * 3**j // 5 + 1) if u % 3]


def divided_difference(z: int, eta: int, degree: int, modulus: int) -> int:
    # Horner construction of (z^degree-eta^degree)/(z-eta), valid even
    # when the denominator is not invertible modulo the modulus.
    result, eta_power = 0, 1
    for _ in range(degree):
        result = (z * result + eta_power) % modulus
        eta_power = eta_power * eta % modulus
    return result


def solve_root(A: int, n: int, u: int, precision: int) -> tuple[int, int]:
    modulus, eta, iterations = 3**precision, 1, 0
    while True:
        residual = (A * pow(eta, n, modulus) - pow(eta, u, modulus) + 1) % modulus
        if residual == 0:
            break
        derivative = (n * A * pow(eta, n - 1, modulus)
                      - u * pow(eta, u - 1, modulus)) % modulus
        assert derivative % 3 == (-u) % 3 and derivative % 3
        eta = (eta - residual * pow(derivative, -1, modulus)) % modulus
        iterations += 1
        assert iterations <= precision
    assert eta % 3 == 1
    return eta, iterations


def run_checks() -> dict:
    coefficient = 22000 * 143**6 * 192
    assert coefficient == 36119367309058176000
    assert coefficient < 10**20
    assert 3 * coefficient < 2 * 10**21
    assert 3**64 > 10**21 * 129**3
    checked = 0
    max_iterations = 0
    max_degree = 0
    sample_valuations = []
    for K in range(1, 13):
        for j in range(4):
            r, x, v = K + j, 3 ** (K - 1), 3 ** (j + 1)
            precision, modulus = 5 * K + 12, 3 ** (5 * K + 12)
            A = 4 * 3**K * pow(2**K, -1, modulus) % modulus
            z = pow(4, x, modulus)
            for u in cofactors(j):
                n = u + v
                assert n < 5 * 3**j
                b, c = 2 * u * x, 2 * 3**r + 2 - K
                assert c >= 1
                phase_numerator = (3**K * pow(2, b + c, modulus)
                                   - pow(2, b, modulus) + 1) % modulus
                polynomial_numerator = (A * pow(z, n, modulus)
                                        - pow(z, u, modulus) + 1) % modulus
                assert phase_numerator == polynomial_numerator
                assert polynomial_numerator != 0
                eta, iterations = solve_root(A, n, u, precision)
                factor = (A * divided_difference(z, eta, n, modulus)
                          - divided_difference(z, eta, u, modulus)) % modulus
                assert factor % 3 == (-u) % 3 and factor % 3
                assert (z - eta) * factor % modulus == polynomial_numerator
                logarithmic_product = (z * pow(eta, -1, modulus) - 1) % modulus
                assert logarithmic_product != 0
                actual_valuation = v3(polynomial_numerator)
                assert actual_valuation == v3(logarithmic_product)
                assert 4 * 3**K + 2 ** (K + 1) <= 6 * 3**K
                max_iterations = max(max_iterations, iterations)
                max_degree = max(max_degree, n)
                if j == 0 or (K in (1, 12) and u == cofactors(j)[-1]):
                    sample_valuations.append({"r": r, "K": K, "j": j,
                                              "u": u, "degree_bound": n,
                                              "inverse_numerator_valuation": actual_valuation})
                checked += 1
    return {"status": "passed", "phase_and_algebraic_root_cases": checked,
            "K_control_range": [1, 12], "j_control_range": [0, 3],
            "all_permitted_unit_cofactors_in_control_bands_checked": True,
            "maximum_tested_polynomial_degree": max_degree,
            "maximum_newton_iterations": max_iterations,
            "yu_coefficient_majorant": coefficient,
            "coefficient_below_10_to_20": True,
            "three_times_coefficient_below_two_times_10_to_21": True,
            "fixed_band_cutoff_integer_check": {
                "three_to_64": 3**64, "right_side": 10**21 * 129**3,
                "strict_inequality_passed": True},
            "sample_inverse_valuations": sample_valuations,
            "uniform_deficit_bound_proved_in_note": "3^(7K-6r)<10^21(r+1)^3",
            "eventual_fixed_band_cutoff_proved_in_note": "r>=max(14j,128)",
            "external_yu_theorem_claimed_to_be_verified_by_sampling": False,
            "remaining_interior_deficits_claimed_absent": False,
            "new_lean_proof_claimed": False}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    receipt = run_checks()
    receipt["source_sha256"] = {
        name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
        for name in ("RESULTS.md", Path(__file__).name)}
    text = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
