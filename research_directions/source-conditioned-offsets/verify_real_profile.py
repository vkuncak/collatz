#!/usr/bin/env python3
"""Exact finite audits for the real-offset profile and residual resonances.

The written proofs establish the uniform estimates. These finite checks
compare independent algebraic descriptions, not numerical convergence rates.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import hashlib
import json
import random


def compositions(total, length):
    for cuts in combinations(range(1, total), length - 1):
        points = (0,) + cuts + (total,)
        yield tuple(points[j + 1] - points[j] for j in range(length))


def offset_numerator(word):
    value = total = 0
    for exponent in word:
        value = 3 * value + (1 << total)
        total += exponent
    return value, total


def reversed_series(word):
    partial = 0
    value = Fraction(0)
    for j, exponent in enumerate(reversed(word)):
        partial += exponent
        value += Fraction(3 ** j, 1 << partial)
    return value


def prefix_controls():
    prefix_checks = reversal_checks = count_checks = 0
    for m in range(2, 8):
        for s in range(m, 2 * m + 3):
            words = list(compositions(s, m))
            count = comb(s - 1, m - 1)
            assert len(words) == count
            count_checks += 1
            for word in words:
                numerator, total = offset_numerator(word)
                assert total == s
                assert Fraction(numerator, 1 << s) == reversed_series(word)
                reversal_checks += 1
            for length in range(1, min(3, m - 1) + 1):
                counts = Counter(word[:length] for word in words)
                for prefix, multiplicity in counts.items():
                    remaining = s - sum(prefix)
                    expected = comb(remaining - 1, m - length - 1)
                    assert multiplicity == expected
                    prefix_checks += 1
                assert sum(counts.values()) == count
    return {"composition_counts": count_checks,
            "prefix_count_identities": prefix_checks,
            "offset_reversal_identities": reversal_checks}


def residual_phase_controls():
    rng = random.Random(1731909)
    checks = 0
    cases = []
    for r in range(1, 7):
        length = 2 * 3 ** r + 1
        c = 29 if r % 2 else 13
        checkpoint = (3 ** (length + 2) + c) // 64
        initial_even = (checkpoint & -checkpoint).bit_length() - 1
        source = checkpoint >> initial_even
        m = 17 * length // 8
        s = 4 * length
        k = length + m + 2
        modulus = 3 ** k
        mesh = Fraction(1 << (s + initial_even + 6), modulus)
        gamma = Fraction(3 ** m, 1 << s)
        assert 8 * k >= 25 * length + 8
        assert 8 * (k - length // 2) >= 21 * length + 8
        for _ in range(5):
            cuts = sorted(rng.sample(range(1, s), m - 1))
            points = [0] + cuts + [s]
            word = tuple(points[j + 1] - points[j] for j in range(m))
            numerator, total = offset_numerator(word)
            assert total == s
            real_offset = Fraction(numerator, 1 << s)
            endpoint_numerator = 3 ** m * source + numerator
            endpoint_residue = endpoint_numerator * pow(1 << s, -1, modulus) % modulus
            for target in (Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(2)):
                quotient = target / mesh
                ell = quotient.numerator // quotient.denominator
                if ell % 3 == 0:
                    ell += 1
                assert ell % 3
                tau = ell * mesh
                assert abs(tau - target) <= 2 * mesh
                frequency = ((1 << (s + initial_even + 6)) * ell) % modulus
                assert frequency % 3
                phase_numerator = (frequency * endpoint_residue) % modulus
                direct = ell * (c * 3 ** m + (1 << (initial_even + 6)) * numerator)
                assert phase_numerator == direct % modulus
                source_phase = Fraction(c * ell, 3 ** (length + 2))
                assert source_phase == Fraction(c, 1 << (initial_even + 6)) * tau * gamma
                real_phase = source_phase + tau * real_offset
                assert (real_phase - Fraction(phase_numerator, modulus)).denominator == 1
                checks += 1
        cases.append({"r": r, "L": length, "m": m, "s": s, "conductor_exponent": k,
                      "initial_even_length": initial_even, "phase_controls": 20})
    return {"exact_phase_equalities": checks, "cases": cases}


def elementary_constants():
    assert 2 ** 32 < 3 ** 21 < 3 ** 25
    # A completely rational certificate that theta=1/2 is permissible
    # for all means at least 32/17: sqrt(3)<7/4, sqrt(2)>7/5,
    # and (7/4)/(1+(32/17)*(7/5-1))=595/596<1.
    assert Fraction(7, 4) ** 2 > 3
    assert Fraction(7, 5) ** 2 < 2
    upper = Fraction(7, 4) / (1 + Fraction(32, 17) * (Fraction(7, 5) - 1))
    assert upper == Fraction(595, 596) < 1
    # Exact first-moment boundaries from R_mu(1)=3/(mu+1).
    assert Fraction(3, 2 + 1) == 1
    assert Fraction(3, 3 + 1) < 1
    return {"source_scale_comparisons": "2^32 < 3^21 < 3^25",
            "half_moment_ratio_majorant_for_mu_at_least_32_over_17": str(upper),
            "first_moment_boundary": "R_2(1)=1; R_mu(1)<1 iff mu>2"}


def main():
    proof = Path(__file__).with_name("REAL_RESONANCE_PROFILE.md")
    receipt = {
        "status": "passed",
        "scope": "Exact finite controls for composition prefix counts, offset reversal, source-resonance algebra and rational constant comparisons. Uniform convergence and non-atomicity have written proofs; no actual residual descent is claimed.",
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "prefix_and_reversal": prefix_controls(),
        "residual_resonance": residual_phase_controls(),
        "constants": elementary_constants(),
    }
    Path(__file__).with_name("real_profile_receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
