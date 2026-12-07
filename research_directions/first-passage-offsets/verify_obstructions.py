#!/usr/bin/env python3
"""Finite exact controls for the written conditional-offset obstructions.

The all-parameter results follow from CONDITIONAL_OBSTRUCTIONS.md. This
checker independently enumerates small compositions, their moments and their
modular offsets. The optional displayed Fourier averages are numerical
illustrations, not proof inputs.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, cos, factorial, pi, sin
from pathlib import Path
import hashlib
import json


def weak_compositions(total, parts):
    for positions in combinations_with_replacement(range(parts), total):
        row = [0] * parts
        for position in positions:
            row[position] += 1
        yield tuple(row)


def falling(n, length):
    if length > n:
        return 0
    return factorial(n) // factorial(n - length)


def rising(n, length):
    if not length:
        return 1
    if not n:
        return 0
    return factorial(n + length - 1) // factorial(n - 1)


def offset(composition):
    # Forward recurrence: y_j=(3*y_{j-1}+1)/2^a_j.
    numerator = 0
    total = 0
    for a in composition:
        numerator = 3 * numerator + (1 << total)
        total += a
    modulus = 3 ** len(composition)
    residue = numerator * pow(1 << total, -1, modulus) % modulus
    return numerator, total, modulus, residue


def moment_controls():
    checks = 0
    enumerated = 0
    for m in range(1, 8):
        for t in range(0, 6):
            rows = list(weak_compositions(t, m))
            count = comb(t + m - 1, t)
            assert len(rows) == count
            enumerated += count
            for k in range(m + 1):
                sums = [sum(row[:k]) for row in rows]
                for ell in range(t + 2):
                    lhs = Fraction(sum(falling(r, ell) for r in sums), count)
                    rhs = Fraction(falling(t, ell) * rising(k, ell), rising(m, ell))
                    assert lhs == rhs
                    checks += 1
                power_moment = Fraction(sum(1 << r for r in sums), count)
                generating_sum = sum(
                    (Fraction(rising(k, ell) * falling(t, ell),
                              factorial(ell) * rising(m, ell))
                     for ell in range(t + 1)),
                    Fraction(0),
                )
                assert power_moment == generating_sum
                if t < m:
                    assert power_moment <= Fraction(m, m - t) ** k
                checks += 1
    return {"weak_compositions": enumerated, "exact_moment_equalities_or_bounds": checks}


def modular_and_tv_controls():
    modular_checks = 0
    tv_checks = 0
    nontrivial_tv_checks = 0
    for m in range(1, 7):
        modulus = 3 ** m
        for t in range(0, 5):
            counts = Counter()
            count = comb(t + m - 1, t)
            for excess in weak_compositions(t, m):
                composition = tuple(e + 1 for e in excess)
                numerator, s, mod, residue = offset(composition)
                assert mod == modulus and s == m + t
                frequency = pow(2, s, modulus)
                assert frequency % 3
                assert frequency * residue % modulus == numerator % modulus
                # Check B from the direct ordered-sum formula as well.
                partial = 0
                direct = 0
                for j, a in enumerate(composition):
                    direct += 3 ** (m - j - 1) * (1 << partial)
                    partial += a
                assert numerator == direct
                z = Fraction(numerator, modulus)
                assert z >= 1 - Fraction(2, 3) ** m
                counts[residue] += 1
                modular_checks += 1
            assert sum(counts.values()) == count
            for k in range(m + 1):
                low_modulus = 3 ** k
                fiber_size = 3 ** (m - k)
                low_counts = Counter()
                for value, multiplicity in counts.items():
                    low_counts[value % low_modulus] += multiplicity
                distance = sum(
                    (abs(Fraction(counts[value], count)
                         - Fraction(low_counts[value % low_modulus], count * fiber_size))
                     for value in range(modulus)),
                    Fraction(0),
                ) / 2
                lower_bound = 1 - Fraction(count, fiber_size)
                support_bound = 1 - Fraction(len(counts), fiber_size)
                assert distance >= lower_bound
                assert distance >= support_bound
                if lower_bound > 0:
                    nontrivial_tv_checks += 1
                tv_checks += 1
    return {"exact_modular_offset_checks": modular_checks,
            "exact_tv_lower_bound_checks": tv_checks,
            "positive_support_lower_bounds": nontrivial_tv_checks}


def exact_entropy_controls():
    rho = Fraction(8 ** 8, 5 ** 5 * 3 ** 8)
    assert 2 ** 8 > 3 ** 5
    assert rho < Fraction(5, 6)
    assert 3 * 5 ** 10 < 6 ** 10
    for q in range(1, 101):
        size = comb(8 * q - 1, 5 * q - 1)
        assert size <= Fraction(8 ** 8, 5 ** 5 * 3 ** 3) ** q
        k = q // 10
        assert Fraction(size, 3 ** (5 * q - k)) <= 3 ** k * rho ** q
    return {"rho": str(rho), "exact_entropy_parameter_cases": 100,
            "mean_above_drift_threshold": "2^8 > 3^5",
            "entropy_below_log3": "8^8 < 5^5*3^8"}


def low_mean_controls():
    records = []
    for m in [1, 10, 20, 40, 60]:
        t = m // 20
        s = m + t
        count = comb(s - 1, m - 1)
        numerator_sum = 0
        real_sum = 0.0
        imag_sum = 0.0
        modulus = 3 ** m
        for excess in weak_compositions(t, m):
            composition = tuple(e + 1 for e in excess)
            numerator, _, _, _ = offset(composition)
            numerator_sum += numerator
            angle = 2 * pi * float(Fraction(numerator % modulus, modulus))
            real_sum += cos(angle)
            imag_sum += sin(angle)
        mean_z = Fraction(numerator_sum, modulus * count)
        z_min = 1 - Fraction(2, 3) ** m
        finite_majorant = sum((Fraction(1, 3) * Fraction(40, 57) ** k
                                for k in range(m)), Fraction(0))
        assert mean_z <= finite_majorant
        assert mean_z - z_min <= Fraction(2, 17)
        records.append({
            "m": m, "s": s, "compositions": count,
            "mean_inverse_offset": float(mean_z),
            "mean_excess_over_lower_endpoint": float(mean_z - z_min),
            "illustrative_fourier_real": real_sum / count,
            "illustrative_fourier_imag": imag_sum / count,
            "illustrative_fourier_magnitude": ((real_sum / count) ** 2
                                                + (imag_sum / count) ** 2) ** 0.5,
        })
    return records


def main():
    proof_path = Path(__file__).with_name("CONDITIONAL_OBSTRUCTIONS.md")
    receipt = {
        "status": "passed",
        "scope": "Exact finite controls for self-contained all-parameter written proofs; numerical Fourier averages are illustrative only.",
        "proof_sha256": hashlib.sha256(proof_path.read_bytes()).hexdigest(),
        "moment_controls": moment_controls(),
        "modular_and_tv_controls": modular_and_tv_controls(),
        "entropy_controls": exact_entropy_controls(),
        "low_mean_controls": low_mean_controls(),
        "proved_uniform_fourier_lower_bound": "1 - 4*pi/17 > 1/17",
    }
    output = Path(__file__).with_name("obstruction_receipt.json")
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
