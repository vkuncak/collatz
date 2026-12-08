#!/usr/bin/env python3
"""Exact endpoint-height controls; candidate labels are not actual words."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "research_directions").is_dir())
COUNTS = Counter()
DETAILS = {}
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
CERTIFICATE = 1672036692832000


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    value = abs(value)
    if not value:
        raise ValueError("zero is not assigned a finite valuation")
    return (value & -value).bit_length() - 1


def height(a_value, d_value):
    common = gcd(abs(a_value), abs(d_value))
    return max(2, (abs(a_value) // common).bit_length(),
               (abs(d_value) // common).bit_length())


def ceil_fraction(value):
    return -((-value.numerator) // value.denominator)


def source_prefix(L, length):
    states, totals, cofactors, word = [(3 ** (L + 2) + 13) // 128], [0], [13], []
    for _ in range(length):
        numerator = 3 * states[-1] + 1
        letter = v2(numerator)
        cofactors.append(3 * cofactors[-1] + (1 << (totals[-1] + 7)))
        totals.append(totals[-1] + letter)
        states.append(numerator >> letter)
        word.append(letter)
    return states, totals, cofactors, word


def barrier(L, index):
    return (3 ** (L + index + 2)).bit_length() - 1 - L - 7


def precision_and_constants():
    check(CERTIFICATE == 2 * 22000 * 41 ** 6 * 8,
          "unchanged_certificate_constant")
    check(3 ** 41 < 1 << 65, "required_rational_barrier_slope")
    check(F(7159 * 110 - 603159, 90000) == F(184331, 90000) > 2,
          "endpoint_carry_threshold_110")
    check(F(7159 * 109 - 603159, 90000) < 2,
          "endpoint_carry_threshold_boundary")
    for L in (163, 164, 191, 192, 193, 1000, 2 * 3 ** 18 + 1, 10 ** 40):
        n, m = 17 * L // 8, 17 * L // 8 - 16
        q = 16 + 3 * m // 4
        check(n - q == (m + 3) // 4, "terminal_precision_horizon_length")
        check(n - q > F(L, 2), "terminal_gain_lower_scale")
        cap = F(1297 * L, 328) + F(171, 41)
        check(cap < 4 * L, "terminal_precision_cap_below_four_L")
        check(F(m, 9) + 1 <= F(17 * L, 72) - F(7, 9) < F(L, 4),
              "odd_center_deviation_bound")
    # These are only formal valuation totals inside the guards, not asserted
    # actual prefixes. The exact barrier increments independently test (3).
    for L in (163, 164, 191, 192, 193):
        n, m = 17 * L // 8, 17 * L // 8 - 16
        q = 16 + 3 * m // 4
        upper_q, upper_n = barrier(L, q), barrier(L, n)
        increments = [barrier(L, index + 1) - barrier(L, index)
                      for index in range(q, n)]
        check(set(increments) <= {1, 2}, "exact_terminal_barrier_increments")
        for slack in (0, 9, upper_q - 51 - (q - 16)):
            total_q = upper_q - slack
            gain = upper_n - total_q
            check(gain == sum(increments) + slack,
                  "exact_terminal_precision_gain_identity")
            check(n - q + slack <= gain <= 2 * (n - q) + slack,
                  "exact_terminal_precision_gain_bounds")


def check_recentering(L, end, anchor, Q, source_end, endpoint, center, category):
    alpha = 3 ** (end - anchor)
    source_anchor = 3 ** (L + anchor + 2)
    precision = Q.bit_length()
    delta = endpoint - center
    shifted = Q * (endpoint - 1) - source_end
    d_value = shifted - Q * (center - 1)
    common = gcd(alpha, abs(d_value))
    check(delta % 2 == 0 and d_value == Q * delta - source_end,
          category + "_exact_pair")
    check(common == gcd(alpha, abs(delta)), category + "_exact_full_gcd")
    check((alpha * source_anchor + d_value) % (1 << precision) == 0,
          category + "_full_terminal_precision")
    if delta:
        check(4 * abs(delta) < L and common <= abs(delta),
              category + "_small_deviation_gcd_bound")
        check(abs(d_value) // common > 1 << precision
              and height(alpha, d_value) > precision,
              category + "_height_exceeds_terminal_precision")
    else:
        check(common == alpha and d_value // common == -source_anchor
              and alpha * source_anchor + d_value == 0,
              category + "_zero_case_reduction")
        check(height(alpha, d_value) > L + anchor + 2,
              category + "_zero_case_height")


def base_band_candidate_controls():
    L, p = 163, 16
    states, totals, cofactors, word = source_prefix(L, 212)
    check(tuple(word[:p]) == P and totals[p] == 51 and cofactors[0] == 13,
          "actual_base_initial_source_and_prefix")
    n, m = 17 * L // 8, 17 * L // 8 - p
    q = p + 3 * m // 4
    total_n = barrier(L, n)
    Q = 1 << (total_n + 7)
    precision_n = total_n + 8
    source_end = 3 ** (L + n + 2)
    gamma = F(source_end, Q * (1 << L))
    gamma_p = F(3 ** (L + p + 2), 1 << (L + 7 + totals[p]))
    multiplier = F(3 ** m, 1 << (total_n - totals[p]))
    incoming_carry = F((1 << L) * cofactors[p], 3 ** (L + p + 2))
    rotation = sum((F(1 << ((3 ** (L + index + 2)).bit_length() - 1),
                      3 ** (L + index + 2))
                    for index in range(p + 1, n)), F(0))
    upper_offset = multiplier / 3 + gamma * rotation / 3
    band_a, band_c = 1 + multiplier, 62 * gamma / 3
    W = upper_offset - band_c - band_a
    lower = multiplier * states[p] + band_a + W / 3
    upper = multiplier * states[p] + band_a + 2 * W / 3
    midpoint = (lower + upper) / 2
    center = 2 * (midpoint // 2) + 1
    first = ceil_fraction(lower)
    first += (1 - first) % 2
    labels = [value for value in range(first, upper.numerator // upper.denominator + 1, 2)
              if value % 3]
    check(1 < gamma < 2 and multiplier * gamma_p == gamma,
          "exact_source_critical_multiplier_identity")
    check(multiplier * states[p] == gamma * ((1 << L) + incoming_carry),
          "original_source_prefix_not_reset")
    check(rotation >= F(7159 * (m - 1), 10000) - F(3, 5),
          "base_rotation_lower_bound_control")
    check(W > 0 and W / 3 < F(2 * m, 9), "exact_central_band_width")
    check(abs(midpoint - center) <= 1 and center % 2 == 1,
          "nearest_odd_band_midpoint")
    check(len(labels) > 0, "candidate_labels_available_for_arithmetic_controls")
    for endpoint in labels:
        candidate_cofactor = Q * endpoint - source_end
        candidate_shifted = candidate_cofactor - Q
        carry = F((1 << L) * candidate_cofactor, source_end)
        check(endpoint % 2 == 1 and endpoint % 3 != 0
              and endpoint >= (1 << L) - 1,
              "candidate_endpoint_arithmetic_conditions")
        check(carry == incoming_carry + (endpoint - multiplier * states[p]) / gamma,
              "candidate_endpoint_carry_identity")
        check(carry > F(7159 * m - 603159, 90000) > 2,
              "candidate_endpoint_carry_lower_bound")
        check(candidate_shifted == Q * (gamma * carry - 1),
              "candidate_terminal_shifted_cofactor_identity")
        check(abs(endpoint - center) < F(m, 9) + 1 < F(L, 4),
              "candidate_odd_center_deviation")
        for anchor in (p, 207, q, n):
            alpha = 3 ** (n - anchor)
            source_anchor = 3 ** (L + anchor + 2)
            common = gcd(alpha, candidate_shifted)
            reduced_d = candidate_shifted // common
            H = height(alpha, candidate_shifted)
            check(reduced_d * (1 << L) > source_anchor,
                  "candidate_direct_terminal_full_reduction_bound")
            check(2 * H > L and precision_n < 8 * H,
                  "candidate_direct_terminal_height_ratio")
            check_recentering(L, n, anchor, Q, source_end, endpoint, center,
                              "candidate_integer_recentering")
            for denominator in (-3, 1, 3, 5):
                for adjustment in (-2, 0, 2):
                    numerator = denominator * center + adjustment
                    if abs(F(endpoint) - F(numerator, denominator)) >= F(L, 4):
                        continue
                    a_value = denominator * alpha
                    d_value = denominator * candidate_shifted - Q * (numerator - denominator)
                    common = gcd(abs(a_value), abs(d_value))
                    check(a_value % 2 == d_value % 2 == 1
                          and (a_value * source_anchor + d_value) % (1 << precision_n) == 0,
                          "rational_recentering_preserves_oddness_and_precision")
                    check(F(d_value, a_value)
                          == -source_anchor * (1 - (endpoint - F(numerator, denominator))
                                               / (gamma * (1 << L))),
                          "rational_recentering_exact_ratio")
                    check(2 * (abs(d_value) // common) > source_anchor
                          and height(a_value, d_value) > L,
                          "rational_recentering_reduced_height_lower_bound")
            for target_precision in (59, precision_n - 1, precision_n):
                modulus = 1 << target_precision
                for desired_a in (1, 3, 5):
                    desired_d = -desired_a * source_anchor + modulus
                    check(gcd(desired_a, abs(desired_d)) == 1,
                          "terminal_span_desired_pair_primitive")
                    difference = alpha * desired_d - desired_a * candidate_shifted
                    check(difference % modulus == 0,
                          "terminal_span_vertical_coefficient_integral")
                    vertical_coefficient = difference // modulus
                    raw_pair = (desired_a * alpha,
                                desired_a * candidate_shifted + modulus * vertical_coefficient)
                    check(raw_pair == (alpha * desired_a, alpha * desired_d)
                          and gcd(abs(raw_pair[0]), abs(raw_pair[1])) == alpha,
                          "terminal_span_primitive_pair_after_odd_reduction")
                    # Change only the hypothetical endpoint label by two.
                    # This is an exact algebraic label shift, not a second orbit.
                    shifted_label = candidate_shifted + 2 * Q
                    changed_vertical = vertical_coefficient - desired_a * (2 * Q // modulus)
                    check(desired_a * shifted_label + modulus * changed_vertical == raw_pair[1],
                          "endpoint_label_shift_is_integer_lift_only")
    DETAILS["base_band_candidates"] = {
        "r": 4, "L": L, "n": n, "q": q, "critical_total": total_n,
        "terminal_precision": precision_n, "candidate_labels": len(labels),
        "scope": "Exact interval and row identities for odd non-three-divisible candidate labels using the original source power and actual certified prefix. No candidate is asserted to be an actual endpoint or to have a full word from C0=13.",
    }
    # These rows really do come from the original base recurrence. They
    # control the recentering identities separately from the formal band.
    end = 212
    Q_actual = 1 << (totals[end] + 7)
    source_actual_end = 3 ** (L + end + 2)
    check(cofactors[end] - Q_actual == Q_actual * (states[end] - 1) - source_actual_end,
          "actual_base_terminal_row_identity")
    check(source_actual_end > Q_actual * (1 << L),
          "actual_base_endpoint_is_guarded_for_identity_control")
    for center_actual in (states[end] - 2, states[end], states[end] + 2):
        check_recentering(L, end, 207, Q_actual, source_actual_end,
                          states[end], center_actual, "actual_base_recentering")
    DETAILS["actual_prefix_controls"] = {
        "anchor": 207, "endpoint": 212, "initial_cofactor": 13,
        "scope": "Actual base prefix identities only; this endpoint is not asserted to be the declared critical terminal index n.",
    }


def main():
    precision_and_constants()
    base_band_candidate_controls()
    inputs = (
        HERE / "ENDPOINT_PRECISION_AND_HEIGHT.md", HERE / "report_fragment.tex",
        HERE / "verify_endpoint_height.py",
        ROOT / "research_directions/precision-constrained-lattice-2026-12-08/arithmetic/PRECISION_CONSTRAINED_LATTICE.md",
        ROOT / "research_directions/precision-constrained-lattice-2026-12-08/NEXT_SOURCE_STEP.md",
        ROOT / "research_directions/source-cofactor-relations-2026-12-08/arithmetic/SMALL_COMBINATION_CERTIFICATE.md",
        ROOT / "research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md",
        ROOT / "research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md",
    )
    result = {
        "status": "passed", "parent_publication": "e4ab65c2c398290a80af00d5bc20d95e92cc721f",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in inputs},
        "scope": [
            "Uniform source-conditional statements have ordinary proofs independent of the finite controls.",
            "Critical-band candidate labels are not asserted actual; the separate original-source controls use the real base prefix only.",
            "No variable initial cofactor, unrelated source power, full nonbase source, charge upper bound or small-pair existence theorem is used or claimed.",
            "No frozen file, shared report, Git state, historical suite or Lean development was modified or replayed.",
        ],
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"], "bindings": len(result["sha256"])}, indent=2))


if __name__ == "__main__":
    main()
