#!/usr/bin/env python3
"""Exact finite controls for OCCUPATION_SPAN_VARIATION.md.

Uniform conclusions are proved in the note. Synthetic formal profiles below
are not claimed to be actual words of the prescribed residual source.
"""

from __future__ import annotations

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import random


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ASSERTIONS = 0


def check(condition: bool, message: str) -> None:
    global ASSERTIONS
    ASSERTIONS += 1
    if not condition:
        raise AssertionError(message)


def encoded(value: F) -> dict[str, int]:
    return {"numerator": value.numerator, "denominator": value.denominator}


def floor(value: F) -> int:
    return value.numerator // value.denominator


def rational_constants() -> dict:
    alpha, beta = F(7159, 10000), F(36341, 50000)
    slope = 13 * alpha / 60 - 8 * beta / 45
    intercept = slope + F(971, 45)
    lam_bar = F(11, 27265)
    sign_slope = slope / 164 - 3 * lam_bar / 16
    sign_intercept = (intercept + 1) / 164 - lam_bar / 4
    check(slope == F(233093, 9000000), "occupation slope")
    check(intercept == F(21603677, 1000000), "occupation intercept")
    check(15 * slope == F(233093, 600000), "weighted slope")
    check(15 * intercept == F(324055155, 1000000), "weighted intercept")
    check(sign_slope == F(16151369, 196308000000), "sign slope")
    check(sign_intercept == F(3004089041, 21812000000), "sign intercept")
    check(slope * 834 - intercept <= 0, "preceding four-bit cutoff")
    check(slope * 835 - intercept > 0, "four-bit cutoff")
    check((intercept + 1) / slope < 873, "empty-return range")
    check(sign_slope * 873 - sign_intercept < 0, "empty-return linear bound")
    for m in range(330, 10001):
        d = 3 * m // 4
        e_star = max(0, floor(slope * m - intercept) + 1)
        first = max(0, floor(F(e_star - 1, 164) - lam_bar * (d - 1) / 4))
        second = max(0, floor(sign_slope * m - sign_intercept))
        check(first >= second, f"rounding order at m={m}")
    return {
        "occupation_slope": encoded(slope),
        "occupation_intercept": encoded(intercept),
        "sign_slope": encoded(sign_slope),
        "sign_intercept": encoded(sign_intercept),
        "four_bit_sufficient_cutoff": 835,
        "integer_rounding_controls_m": [330, 10000],
    }


def affine_certificate() -> dict:
    lower, upper = F(1054, 665), F(485, 306)
    check(2**1054 < 3**665, "lower logarithm certificate")
    check(3**306 < 2**485, "upper logarithm certificate")
    check(3**41 < 2**65, "positive lambda certificate")
    check(lower < upper < F(65, 41), "rational sandwich order")
    check(F(65, 41) - lower == F(11, 27265), "lambda upper certificate")
    check(F(65, 41) - upper == F(5, 12546), "lambda lower certificate")
    rows = []
    for d in range(1, 62):
        w = floor(lower * d) + 1
        margin = F(w) + F(65 * d, 41) - 2 * upper * d - F(1, 41)
        check(margin >= F(52, 6273), f"contracting affine comparison {d}")
        rows.append({"length": d, "smallest_possible_w": w, "margin": encoded(margin)})
    check(min(rows, key=lambda row: F(**{
        "numerator": row["margin"]["numerator"],
        "denominator": row["margin"]["denominator"],
    }))["length"] == 41, "minimum comparison index")
    tail_upper = F(1, 41) - (F(65, 41) - upper) * 62
    check(tail_upper == F(-2, 6273), "all-length tail cutoff")
    for d, w in ((12, 19), (53, 84)):
        check(65 * d - 41 * w == 1, "affine equality determinant")
        check(lower * d > w, "equality pair expands")
        check(3**d > 2**w, "independent equality pair sign")
    return {
        "power_certificates": ["2^1054 < 3^665", "3^306 < 2^485", "3^41 < 2^65"],
        "contracting_comparisons": rows,
        "contracting_minimum": {"length": 41, "margin": encoded(F(52, 6273))},
        "nonpositive_rhs_from_length": 62,
        "sharp_expanding_pairs": [[12, 19], [53, 84]],
    }


def profile_controls() -> dict:
    """Exact barrier-respecting formal controls; no source actualness claim."""
    alpha, beta = F(7159, 10000), F(36341, 50000)
    rng = random.Random(20261208)
    records = []
    for length in (163, 1000):
        p, t = 16, 51
        n = 17 * length // 8
        m = n - p
        d = 3 * m // 4
        q = p + d
        powers = [3 ** (length + i + 2) for i in range(n + 1)]
        exponents = [value.bit_length() - 1 for value in powers]
        barriers = [value - length - 7 for value in exponents]
        weights = {i: F(2 ** exponents[i], powers[i]) for i in range(p + 1, n)}
        h_cut = sum((weights[i] for i in range(p + 1, q + 1)), F())
        h_tail = sum((weights[i] for i in range(q + 1, n)), F())
        gamma = F(powers[n], 2 ** exponents[n])
        gamma_p = F(powers[p], 2 ** (length + 7 + t))
        c = F(62, 3) - 2 / gamma - F(4, 3) / gamma_p
        threshold = F(2, 3) * (h_cut + h_tail) + c
        check(1 < gamma < 2 and gamma_p > 24, "formal coefficient hypotheses")
        check(c < F(59, 3), "formal threshold constant")
        check(alpha * d - F(3, 5) <= h_cut <= beta * d + F(3, 5), "exposed rotation control")
        tail_size = m - 1 - d
        check(alpha * tail_size - F(3, 5) <= h_tail <= beta * tail_size + F(3, 5), "tail rotation control")
        profiles = [[level] * d for level in range(8)]
        for _ in range(24):
            profile = [rng.randrange(9)]
            for index in range(p + 2, q + 1):
                max_slack = min(12, profile[-1] + barriers[index] - barriers[index - 1] - 1)
                profile.append(rng.randrange(max_slack + 1))
            profiles.append(profile)
        failures = successes = 0
        for profile in profiles:
            sums = [t] + [barriers[i] - profile[i - p - 1] for i in range(p + 1, q + 1)]
            check(all(b > a for a, b in zip(sums, sums[1:])), "formal positive valuations")
            check(all(sums[i - p] <= barriers[i] for i in range(p + 1, q + 1)), "formal prefix barriers")
            # The remaining profile is S_i=U_i; its positive join proves nonemptiness.
            check(barriers[q + 1] > sums[-1], "formal upper-tail join")
            r_cut = sum((weights[i] / 2 ** profile[i - p - 1] for i in range(p + 1, q + 1)), F())
            j_mass = sum((weights[i] * (F(16, 2 ** profile[i - p - 1]) - 1)
                          for i in range(p + 1, q + 1) if profile[i - p - 1] <= 3), F())
            counts = [sum(value <= level for value in profile) for level in range(4)]
            weighted_count = 8 * counts[0] + 4 * counts[1] + 2 * counts[2] + counts[3]
            check(r_cut <= (h_cut + j_mass) / 16, "weighted occupation envelope")
            check(j_mass <= weighted_count, "weighted nested-count comparison")
            if h_cut - r_cut <= threshold:
                failures += 1
                exact_lower = F(13, 3) * h_cut - F(32, 3) * h_tail - 16 * c
                check(j_mass >= exact_lower, "exact survivor mass implication")
                check(weighted_count > F(233093, 600000) * m - F(324055155, 1000000), "uniform dyadic profile implication")
                check(counts[3] > F(233093, 9000000) * m - F(21603677, 1000000), "uniform shallow count implication")
            else:
                successes += 1
            if min(profile) >= 4 and m >= 835:
                check(h_cut - r_cut > threshold, "all-four-bit sufficient loss control")
        records.append({
            "comparison_exponent_L": length,
            "odd_horizon_n": n,
            "remaining_length_m": m,
            "exposed_length_d": d,
            "formal_profiles": len(profiles),
            "loss_failures": failures,
            "loss_successes": successes,
            "actual_source_asserted": False,
            "scope": "L=163 matches the base contract constants; L=1000 is only a synthetic rotation/barrier control.",
        })
    for length in range(163, 501):
        for level in range(4):
            scale = 2 ** (level + 1)
            check(scale * (2**length + length + F(7, 9)) < (scale + 1) * (2**length - 1), "actual-height inequality control")
    return {"records": records, "height_controls_L": [163, 500]}


def bounded_return_controls() -> dict:
    """Independent exact coefficient paths; actual source is not asserted."""
    rng = random.Random(41205384)
    lam_bar = F(11, 27265)
    records = []
    powers = {d: 3**d for d in range(1, 81)}
    for trial in range(20):
        count = 400 + 11 * trial
        coefficient = F(3, 2)
        span = 0
        signs = []
        for _ in range(count):
            d = rng.randrange(1, 81)
            # Choose any available return total retaining 1<Gamma<16.
            approx = powers[d].bit_length() - 1
            options = []
            for w in range(max(d, approx - 3), approx + 5):
                next_value = coefficient * F(powers[d], 2**w)
                if 1 < next_value < 16:
                    options.append((w, next_value))
            check(bool(options), "bounded return choice exists")
            w, coefficient = rng.choice(options)
            signs.append(1 if powers[d] > 2**w else -1)
            span += d
            check(1 < coefficient < 16, "exact selected coefficient range")
        changes = sum(a != b for a, b in zip(signs, signs[1:]))
        rational_lower = max(0, floor(F(count, 164) - lam_bar * span / 4))
        check(changes >= rational_lower, "direct span sign-change control")
        records.append({"returns": count, "span": span, "sign_changes": changes, "proved_lower_bound": rational_lower})
    # Concentrate the return lengths at the two sharp affine pairs, with
    # occasional contracting returns required by the bounded coefficient.
    coefficient = F(3, 2)
    span = 0
    signs = []
    for index in range(2500):
        d, w = ((12, 19) if index % 2 == 0 else (53, 84))
        ratio = F(3**d, 2**w)
        if coefficient * ratio >= 16:
            d, w, ratio = 1, 4, F(3, 16)
        coefficient *= ratio
        check(1 < coefficient < 16, "sharp-pair path stays bounded")
        span += d
        signs.append(1 if ratio > 1 else -1)
    changes = sum(a != b for a, b in zip(signs, signs[1:]))
    lower_bound = max(0, floor(F(len(signs), 164) - lam_bar * span / 4))
    check(lower_bound >= 6, "nontrivial sharp-pair lower bound")
    check(changes >= lower_bound, "sharp-pair sign-change control")
    return {
        "random_exact_paths": records,
        "sharp_pair_path": {"returns": len(signs), "span": span, "sign_changes": changes, "proved_lower_bound": lower_bound},
        "actual_source_asserted": False,
    }


def main() -> None:
    constants = rational_constants()
    affine = affine_certificate()
    profiles = profile_controls()
    returns = bounded_return_controls()
    dependencies = [
        HERE / "OCCUPATION_SPAN_VARIATION.md",
        Path(__file__).resolve(),
        ROOT / "research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md",
        ROOT / "research_directions/occupation-and-switch-extensions-2026-12-08/RETURN_DICTIONARY_AND_SIGN_CHANGES.md",
    ]
    receipt = {
        "status": "passed",
        "date": "2026-12-08",
        "baseline": "b0234f3",
        "assertions": ASSERTIONS,
        "constants": constants,
        "affine_separation": affine,
        "occupation_controls": profiles,
        "return_controls": returns,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in dependencies},
        "limitations": [
            "Uniform conclusions are proved in OCCUPATION_SPAN_VARIATION.md; finite controls do not infer them from samples.",
            "Synthetic formal profiles and bounded-coefficient return paths are not asserted to come from the prescribed source.",
            "No source-dependent occupation or sign-change upper bound is proved.",
            "No historical research suite, Lean replay, or external peer review was performed.",
        ],
    }
    destination = HERE / "occupation_span_receipt.json"
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": ASSERTIONS, "receipt": str(destination.relative_to(ROOT))}))


if __name__ == "__main__":
    main()
