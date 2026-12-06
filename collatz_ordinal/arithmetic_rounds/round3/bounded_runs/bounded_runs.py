#!/usr/bin/env python3
"""Exact controls for BOUNDED_RUNS.md; not a general analytic cutoff solver."""

from fractions import Fraction
import json


def valuation3_integer(n: int) -> int:
    if n == 0:
        raise ValueError("zero has no finite valuation")
    n = abs(n)
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def valuation3_rational(x: Fraction) -> int:
    return valuation3_integer(x.numerator) - valuation3_integer(x.denominator)


def power_difference_valuation(multiplier: int, base: int, exponent: int, subtract: int) -> int:
    """Evaluate a known nonzero difference's valuation by exact modular lifts."""
    modulus = 3
    v = 0
    while (multiplier * pow(base, exponent, modulus) - subtract) % modulus == 0:
        v += 1
        modulus *= 3
    return v


def main() -> None:
    majorant = 22000 * 29**6 * 32
    assert majorant == 418755617984000 < 10**15
    residue_checks = 0
    constants = []
    for b0 in range(-10, 11):
        c = valuation3_rational(25 * Fraction(4)**b0 - 1)
        assert c >= 1
        constants.append({"constant_term": b0, "exclusion_from_r": c})
        for c1 in range(-1, 3):
            for c2 in range(3):
                for r in range(1, 9):
                    t = 3**r
                    b = b0 + c1 * t + c2 * t * t
                    if b < 1:
                        continue
                    v = power_difference_valuation(25, 4, b, 1)
                    if r >= c:
                        assert v == c and v != r + 2
                    residue_checks += 1
    worked = []
    for r in range(1, 11):
        t = 3**r
        H = 6 * (1 << (5 * t)) - (1 << (3 * t)) - (1 << (2 * t)) + 6
        assert valuation3_integer(H) == r + 1
        assert t > r
        worked.append({"r": r, "t": t, "numerator_bit_length": H.bit_length(),
                       "numerator_valuation": r + 1,
                       "first_odd_length_required": t,
                       "maximum_integral_first_odd_length": r})
    for r in range(1, 7):
        for b in range(2, 100, 2):
            v1 = power_difference_valuation(5, 2, b, -1)
            v2 = power_difference_valuation(25, 4, b, 1)
            assert v1 == v2
    print(json.dumps({"status": "passed", "uniform_proof": "BOUNDED_RUNS.md",
                      "yu_coefficient_integer_majorant": majorant,
                      "safe_yu_coefficient": 10**15,
                      "polynomial_residue_controls": residue_checks,
                      "constant_term_controls": constants,
                      "worked_cancellation_controls": worked,
                      "general_analytic_cutoff_implemented": False,
                      "finite_checks_are_not_the_uniform_proofs": True}, indent=2))


if __name__ == "__main__":
    main()
