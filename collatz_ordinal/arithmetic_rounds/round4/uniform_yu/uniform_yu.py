#!/usr/bin/env python3
"""Exact arithmetic controls and polynomial cutoffs for UNIFORM_YU.md."""

from fractions import Fraction
import json


C0 = 10**15


def valuation3(n: int) -> int:
    if n == 0:
        raise ValueError("zero valuation is infinite")
    n = abs(n)
    result = 0
    while n % 3 == 0:
        n //= 3
        result += 1
    return result


def polynomial_cutoff(A: int, degree: int) -> dict:
    if A < 1 or degree < 0:
        raise ValueError("A >= 1 and degree >= 0 required")
    M = A.bit_length()
    n = 4
    while (1 << n) < C0 * (2 + M + degree * n)**2:
        n += 1
    threshold = 1 << n
    majorant = C0 * (2 + M + degree * n)**2
    assert threshold >= majorant
    if n > 4:
        assert 1 << (n - 1) < C0 * (2 + M + degree * (n - 1))**2
    return {"polynomial_coefficient": A, "polynomial_degree": degree,
            "coefficient_bit_length": M, "binary_exponent": n,
            "excluded_from_residual_index": threshold,
            "integer_right_side_at_threshold": majorant,
            "scope": "all deficits K and every r at or above the threshold"}


def exponent_lift(target: int, precision: int) -> int:
    """Return y in [0,3**(precision-1)) with 4**y=target mod3**precision."""
    assert precision >= 1 and target % 3 == 1
    y, step = 0, 1
    for power in range(2, precision + 1):
        modulus = 3**power
        candidates = [y + digit * step for digit in range(3)
                      if pow(4, y + digit * step, modulus) == target % modulus]
        assert len(candidates) == 1
        y = candidates[0]
        step *= 3
    assert 0 <= y < 3**(precision - 1)
    return y


def check_shadow(r: int, K: int) -> dict:
    L = 2 * 3**r + 1
    a, c = K + r + 2, L + 1 - K
    modulus = 3**a
    Z = (3**K * pow(2, c, modulus) - 1) % modulus
    target = -pow(Z, -1, modulus) % modulus
    y = exponent_lift(target, a)
    b = 2 * y
    assert b > 0 and valuation3(b) == K - 1
    assert (pow(2, b, modulus) * Z + 1) % modulus == 0
    numerator_alpha, denominator_alpha = 2**K - 4 * 3**K, 2**K
    alpha = Fraction(numerator_alpha, denominator_alpha)
    assert alpha < 0 and alpha.numerator % 3 != 0
    assert max(abs(alpha.numerator), alpha.denominator) < 4**(K + 1)
    v = K + r + 1
    low, high = 3**v, 3**(v + 1)
    assert (numerator_alpha * pow(2, b, low) - denominator_alpha) % low == 0
    assert (numerator_alpha * pow(2, b, high) - denominator_alpha) % high != 0
    return {"r": r, "K": K, "constructed_even_exponent": b,
            "inverse_congruence_precision": a, "shadow_valuation": v,
            "within_original_even_length_bound": b <= 2 * 3**r - 1,
            "smaller_source_claimed": False}


def main() -> None:
    majorant = 22000 * 29**6 * 32
    assert majorant == 418755617984000 < C0
    controls = [check_shadow(r, K) for r in range(1, 17) for K in range(1, r + 1)]
    cutoffs = [polynomial_cutoff(A, d) for A, d in [(1, 0), (1, 1), (1, 2), (10, 3), (10**6, 10)]]
    print(json.dumps({"status": "passed", "uniform_proof": "UNIFORM_YU.md",
                      "yu_integer_majorant": majorant, "uniform_coefficient_C0": C0,
                      "generated_shadow_controls": len(controls),
                      "shadow_control_ranges": {"r": [1, 16], "K": "1 through r"},
                      "shadow_controls": controls, "polynomial_cutoff_certificates": cutoffs,
                      "finite_controls_are_not_the_uniform_theorem": True}, indent=2))


if __name__ == "__main__":
    main()
