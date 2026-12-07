#!/usr/bin/env python3
"""Exact finite cutoff certificates for fixed pumped anchor words.

See PUMPING.md for uniform proofs.  A returned bound excludes every
residual index above it; it does not claim that every smaller index works.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round1/prefixes"))
from prefixes import KNOWN_WORD, affine_data, classify, valuation3


def inverse(word: str, target: int | Fraction) -> Fraction:
    h, s, beta = affine_data(word)
    return (2**h * target - beta) / Fraction(3**s)


def rational_record(value: Fraction | int) -> dict:
    value = Fraction(value)
    return {"numerator": value.numerator, "denominator": value.denominator}


def nonintegral_suffix_bound(suffix: str, k: int) -> dict | None:
    """A nonintegral shadow permits at most one r by denominator matching."""
    h, s, beta = affine_data(suffix)
    shadow = inverse(suffix, 2 * 3**k - 1)
    if shadow.denominator == 1:
        assert shadow > 0
        return None
    denominator_depth = valuation3(shadow.denominator)
    assert shadow.denominator == 3**denominator_depth
    candidate = s - k - 1 - denominator_depth
    guard = False
    if candidate >= 1:
        L = 2 * 3**candidate + 1
        modulus = 3**s
        guard = (pow(2, h + L, modulus) * 3**k - 2**h - beta) % modulus == 0
    return {"kind": "nonintegral suffix shadow", "suffix": suffix,
            "shadow": rational_record(shadow),
            "denominator_depth": denominator_depth,
            "only_possible_index": candidate if candidate >= 1 else None,
            "suffix_integrality_guard": guard,
            "residual_index_bound": candidate if guard else 0}


def ceil_fraction(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def single_pump(prefix: str, pump: str, suffix: str, k: int = 1) -> dict:
    h, s, beta = affine_data(pump)
    if h == 0 or k < 1:
        raise ValueError("the pump must be nonempty and k positive")
    p, q = 3**s, 2**h
    hp, sp, bp = affine_data(prefix)
    hr, sr, br = affine_data(suffix)
    result = {"prefix": prefix, "pump": pump, "suffix": suffix,
              "anchor_index": k}
    suffix_case = nonintegral_suffix_bound(suffix, k)
    if suffix_case is not None:
        return result | suffix_case
    if s == 0:
        return result | {"kind": "bounded total odd count",
                         "residual_index_bound": max(0, sp + sr - k - 2)}
    shadow = inverse(suffix, 2 * 3**k - 1)
    assert shadow.denominator == 1
    if p > q:
        constant = (p - q) * shadow.numerator + beta
        assert constant > 0
        v = valuation3(constant)
        threshold = max(1, v + sr - k)
        tmax = v // s
        bound = max(0, threshold - 1, sp + sr + s * tmax - k - 2)
        return result | {"kind": "forward expanding pump",
                         "shadow": shadow.numerator, "block_constant": constant,
                         "constant_valuation": v, "large_index_threshold": threshold,
                         "large_index_exponent_bound": tmax,
                         "residual_index_bound": bound}
    assert p < q
    # Inv_P(x) = ap*x-bp0; Inv_R(A_r) = c*N_r+e.
    ap, bp0 = Fraction(2**hp, 3**sp), Fraction(bp, 3**sp)
    ar, br0 = Fraction(2**hr, 3**sr), Fraction(br, 3**sr)
    c = ar * 3**k
    e = c - ar - br0
    fixed_point = Fraction(beta, q - p)
    f = ap * fixed_point - bp0
    n_threshold = max(1, ceil_fraction(2 * abs(e - fixed_point) / c),
                      ceil_fraction(2 * abs(f)))
    r_threshold = 1
    while 2 * 3**r_threshold + 1 < n_threshold.bit_length():
        r_threshold += 1
    B = 3 / (ap * c)
    if B <= 1:
        tmax = -1
        bound = r_threshold - 1
    else:
        # Bernoulli: (q/p)^t >= 1+t*(q-p)/p; strict lambda^t < B.
        tmax = ceil_fraction(Fraction(p, q - p) * (B - 1)) - 1
        bound = max(r_threshold - 1, sp + sr + s * tmax - k - 2, 0)
    return result | {"kind": "forward contracting pump",
                     "inverse_multiplier": rational_record(Fraction(q, p)),
                     "fixed_point": rational_record(fixed_point),
                     "input_threshold": n_threshold,
                     "large_index_threshold": r_threshold,
                     "multiplier_power_strict_upper_bound": rational_record(B),
                     "large_index_exponent_bound": tmax,
                     "residual_index_bound": bound}


def bounded_expression(fixed: list[str], pumps: list[str]) -> dict:
    """Certificate for P0 U1^t1 P1 ... Uh^th Ph at anchor k=1."""
    if len(fixed) != len(pumps) + 1:
        raise ValueError("one more fixed word than pump is required")
    for word in fixed:
        affine_data(word)
    for pump in pumps:
        if affine_data(pump)[1] == 0:
            raise ValueError("every variable pump must contain an odd bit")

    def recurse(j: int, suffix: str) -> dict:
        suffix_case = nonintegral_suffix_bound(suffix, 1)
        if suffix_case is not None:
            return suffix_case
        if j == 0:
            classified = classify(suffix, 1)
            return {"kind": "fixed word", "word": suffix,
                    "residual_index_bound": classified["residual_hit"] or 0,
                    "classification": classified}
        _, sr, _ = affine_data(suffix)
        shadow = inverse(suffix, 5).numerator
        pump = pumps[j - 1]
        h, s, beta = affine_data(pump)
        constant = (3**s - 2**h) * shadow + beta
        # A zero value would be an integer cycle reaching the nonperiodic state 5.
        assert constant != 0
        v = valuation3(constant)
        threshold, tmax = max(1, v + sr - 1), v // s
        branches = []
        bound = threshold - 1
        for t in range(tmax + 1):
            child = recurse(j - 1, fixed[j - 1] + pump * t + suffix)
            branches.append({"exponent": t, "certificate": child})
            bound = max(bound, child["residual_index_bound"])
        return {"kind": "rightmost odd pump", "pump_index": j,
                "pump": pump, "suffix": suffix, "shadow": shadow,
                "block_constant": constant, "constant_valuation": v,
                "large_index_threshold": threshold,
                "large_index_exponent_bound": tmax,
                "branches": branches, "residual_index_bound": bound}

    certificate = recurse(len(pumps), fixed[-1])
    return {"fixed_words": fixed, "pumps": pumps, "anchor_index": 1,
            "residual_index_bound": certificate["residual_index_bound"],
            "certificate": certificate}


def words_through(length: int) -> list[str]:
    return [format(bits, f"0{h}b") if h else ""
            for h in range(length + 1) for bits in range(1 << h)]


def direct_hit(word: str, k: int, r: int) -> bool:
    h, s, beta = affine_data(word)
    L = 2 * 3**r + 1
    N = (1 << L) - 1
    numerator = (1 << h) * (3**k * (1 << L) - 1) - beta
    return numerator % 3**s == 0 and 0 < numerator < 3**s * N


def controls() -> dict:
    checked = families = 0
    kinds: dict[str, int] = {}
    for prefix in words_through(2):
        for suffix in words_through(2):
            for pump in words_through(3)[1:]:
                for k in (1, 2, 3):
                    certificate = single_pump(prefix, pump, suffix, k)
                    bound = certificate["residual_index_bound"]
                    kinds[certificate["kind"]] = kinds.get(certificate["kind"], 0) + 1
                    families += 1
                    for t in range(5):
                        word = prefix + pump * t + suffix
                        for r in range(1, 7):
                            if direct_hit(word, k, r):
                                assert r <= bound
                            checked += 1
    repeated_known = single_pump("", KNOWN_WORD, "", 1)
    assert repeated_known["residual_index_bound"] == 2
    assert direct_hit(KNOWN_WORD, 1, 2)
    odd_run_expression = bounded_expression(["", "0", "00", "0", "0", "00"], ["1"] * 5)
    assert odd_run_expression["residual_index_bound"] >= 2
    assert "".join("1" * a + "0" * b for a, b in [(4, 1), (3, 2), (1, 1), (6, 1), (1, 2)]) == KNOWN_WORD
    simple_expression = bounded_expression(["", "0", ""], ["1", "1"])
    multi_checked = 0
    for t1 in range(7):
        for t2 in range(7):
            for r in range(1, 7):
                if direct_hit("1" * t1 + "0" + "1" * t2, 1, r):
                    assert r <= simple_expression["residual_index_bound"]
                multi_checked += 1
    return {"status": "passed", "uniform_proof": "PUMPING.md",
            "single_pump_families_checked": families,
            "direct_single_pump_inverse_checks": checked,
            "single_pump_certificate_kinds": kinds,
            "finite_single_pump_ranges": {"prefix_suffix_length": [0, 2],
                                          "pump_length": [1, 3], "k": [1, 2, 3],
                                          "t": [0, 4], "r": [1, 6]},
            "positive_repeated_prefix_control": repeated_known,
            "five_variable_odd_runs_fixed_even_lengths": odd_run_expression,
            "two_pump_control": simple_expression,
            "direct_two_pump_inverse_checks": multi_checked,
            "finite_controls_are_not_the_uniform_proof": True}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("check")
    single = sub.add_parser("single")
    single.add_argument("prefix")
    single.add_argument("pump")
    single.add_argument("suffix")
    single.add_argument("--k", type=int, default=1)
    args = parser.parse_args()
    result = controls() if args.command == "check" else single_pump(args.prefix, args.pump, args.suffix, args.k)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
