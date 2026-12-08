#!/usr/bin/env python3
"""Exact controls for the sufficient certificate, not a verification of Yu."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import factorial, gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
K0 = 22000 * 41 ** 6 * 8
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if not value:
        raise ValueError("zero has no finite valuation in this checker")
    value = abs(value)
    return (value & -value).bit_length() - 1


def reduced_data(a_value, d_value):
    common = gcd(abs(a_value), abs(d_value))
    reduced_a, reduced_d = a_value // common, d_value // common
    height = max(2, abs(reduced_a).bit_length(), abs(reduced_d).bit_length())
    return common, reduced_a, reduced_d, height


def constants_and_horizon():
    check(K0 == 836018346416000, "Yu_integer_majorant")
    check(2 * K0 == 1672036692832000, "certificate_integer_coefficient")
    check(Fraction(57, 2) ** 2 * 2 < 41 ** 2, "square_root_majorant")
    check(sum(Fraction(4 ** k, factorial(k)) for k in range(7)) > 40,
          "positive_partial_sum_proves_exp_four_above_forty")
    check(3 ** 41 < 2 ** 65, "rational_barrier_slope_bound")
    check(15 * 163 > 1368, "uniform_precision_cap_base_case")
    check(22 * 3 ** 4 > 41, "uniform_exponent_comparison_base_case")
    # These ordinary r values test the symbolic inequalities only. No z_r
    # or power 3^L is constructed, and no certified nonbase r is simulated.
    for r in (4, 5, 6, 9, 18, 32, 64, 128):
        L = 2 * 3 ** r + 1
        n = 17 * L // 8
        q = 16 + 3 * (n - 16) // 4
        check(16 <= q <= n <= Fraction(17 * L, 8), "horizon_order_control")
        for anchor in (16, q, n):
            exponent = L + anchor + 2
            check(exponent <= Fraction(25 * L + 16, 8) < 3 ** (r + 2),
                  "source_exponent_bound_control")
        cap = Fraction(1297 * L, 328) + Fraction(171, 41)
        check(cap < 4 * L, "guard_precision_cap_control")
        check(4 * L < 2 * K0 * (L + 1) * (r + 2), "zero_case_threshold_control")
    DETAILS["constant_checks"] = {
        "K0": K0, "twice_K0": 2 * K0,
        "r_controls": [4, 5, 6, 9, 18, 32, 64, 128],
        "scope": "Exact integer/rational controls of the uniform proof's constants; no logarithmic theorem is tested numerically.",
    }


def signed_reduction_controls():
    odd_values = (-31, -15, -7, -5, -3, -1, 1, 3, 5, 7, 15, 31)
    zero_cases = 0
    for a_value, d_value in product(odd_values, repeat=2):
        common, reduced_a, reduced_d, height = reduced_data(a_value, d_value)
        check(common % 2 == 1 and gcd(abs(reduced_a), abs(reduced_d)) == 1,
              "signed_odd_reduction")
        maximum = max(abs(reduced_a), abs(reduced_d))
        check(maximum < 2 ** height and height >= 2,
              "bit_length_logarithmic_height_majorant")
        ratio = Fraction(abs(reduced_a), abs(reduced_d))
        check(Fraction(1, maximum) <= ratio <= maximum,
              "absolute_log_ratio_majorant")
        check(height + 4 <= 3 * height < 10 * height,
              "principal_log_divided_by_ten_majorant")
        for exponent in (1, 2, 5, 13):
            raw = a_value * 3 ** exponent + d_value
            reduced = reduced_a * 3 ** exponent + reduced_d
            check(raw == common * reduced, "exact_reduction_identity")
            if raw:
                check(v2(raw) == v2(reduced), "odd_gcd_preserves_dyadic_precision")
            else:
                zero_cases += 1
                check(abs(reduced_a) == 1 and abs(reduced_d) == 3 ** exponent,
                      "generic_zero_reduced_target")
                check(height > exponent, "generic_zero_bit_length")
    check(zero_cases > 0, "generic_zero_controls_present")
    # Without the odd-common-factor hypothesis, one really loses precision.
    raw = 6 * 3 ** 5 + 10
    reduced = 3 * 3 ** 5 + 5
    check(v2(raw) == v2(reduced) + 1, "even_gcd_precision_loss_negative_control")
    DETAILS["generic_reduction_scope"] = {
        "signed_pairs": len(odd_values) ** 2, "exponents": [1, 2, 5, 13],
        "zero_controls": zero_cases,
        "scope": "Generic signed integer controls; these pairs are not asserted to arise from prescribed source rows.",
    }


def actual_base_controls():
    r, L = 4, 163
    states = [(3 ** (L + 2) + 13) // 128]
    totals, cofactors, valuations = [0], [13], []
    for _ in range(214):
        numerator = 3 * states[-1] + 1
        valuation = v2(numerator)
        cofactors.append(3 * cofactors[-1] + (1 << (totals[-1] + 7)))
        totals.append(totals[-1] + valuation)
        states.append(numerator >> valuation)
        valuations.append(valuation)
    check(tuple(valuations[:16]) == P and totals[16] == 51,
          "actual_base_certified_prefix")
    check(tuple(valuations[207:214]) == (2, 3, 1, 1, 1, 4, 2),
          "actual_base_selected_words")
    shifted = [cofactor - (1 << (total + 7))
               for cofactor, total in zip(cofactors, totals)]
    for index, (state, total, cofactor, shifted_cofactor) in enumerate(
            zip(states, totals, cofactors, shifted)):
        source_power = 3 ** (L + index + 2)
        check(source_power + cofactor == (1 << (total + 7)) * state,
              "actual_base_full_prefix_decomposition")
        check(cofactor % 2 == shifted_cofactor % 2 == state % 2 == 1,
              "actual_base_odd_cofactors_and_terminal_states")
        check((source_power + shifted_cofactor) % (1 << (total + 8)) == 0,
              "actual_base_terminal_oddness_congruence")

    n = 17 * L // 8
    q = 16 + 3 * (n - 16) // 4
    selected = (16, 207, 209, 212, 214)
    guard_table = []
    for index in selected:
        barrier = (3 ** (L + index + 2)).bit_length() - 1 - L - 7
        check(totals[index] <= barrier and index <= q, "actual_base_selected_guard")
        guard_table.append({"i": index, "S_i": totals[index], "U_i": barrier})

    cancellation_example = None
    vector_count = 0
    for anchor, endpoints in ((16, (16, 207, 209)),
                              (207, (207, 209, 212, 214)),
                              (209, (209, 212, 214))):
        exponent = L + anchor + 2
        power = 3 ** exponent
        alphas = [3 ** (endpoint - anchor) for endpoint in endpoints]
        for coefficients in product(range(-2, 3), repeat=len(endpoints)):
            a_value = sum(coefficient * alpha for coefficient, alpha
                          in zip(coefficients, alphas))
            if a_value % 2 == 0:
                continue
            vector_count += 1
            d_value = sum(coefficient * shifted[endpoint] for coefficient, endpoint
                          in zip(coefficients, endpoints))
            check(d_value % 2 == 1, "actual_combination_odd_denominator")
            common, reduced_a, reduced_d, height = reduced_data(a_value, d_value)
            precision = min(totals[endpoint] + 8 + v2(coefficient)
                            for coefficient, endpoint in zip(coefficients, endpoints)
                            if coefficient)
            combined = a_value * power + d_value
            independent_sum = sum(coefficient * (1 << (totals[endpoint] + 7))
                                  * (states[endpoint] - 1)
                                  for coefficient, endpoint in zip(coefficients, endpoints))
            check(combined == independent_sum, "actual_combination_independent_state_sum")
            check(combined % (1 << precision) == 0, "actual_combination_guaranteed_precision")
            check(precision < 4 * L, "actual_combination_guard_precision_cap")
            check(common % 2 == 1, "actual_combination_gcd_odd")
            check(precision < 2 * K0 * height * (r + 2),
                  "actual_combination_certificate_not_satisfied")
            if combined:
                exact_precision = v2(combined)
                check(exact_precision >= precision, "actual_precision_lower_bound")
                check(exact_precision == v2(reduced_a * power + reduced_d),
                      "actual_reduced_precision_preserved")
                if exact_precision > precision and cancellation_example is None:
                    cancellation_example = {
                        "anchor": anchor, "endpoints": list(endpoints),
                        "coefficients": list(coefficients),
                        "guaranteed_B": precision, "exact_valuation": exact_precision,
                    }
            else:
                check(abs(reduced_a) == 1 and abs(reduced_d) == power and height > exponent,
                      "actual_small_vector_zero_height")
    check(cancellation_example is not None, "guaranteed_precision_can_be_strict")

    # A source-dependent coefficient choice makes an actual zero expression.
    # This checks the exception separately, rather than silently applying Yu.
    anchor, exponent = 207, L + 207 + 2
    endpoints = (209, 212)
    coefficients = (4 * (states[212] - 1), -(states[209] - 1) // 2)
    check(8 * (states[212] - 1) == 27 * (states[209] - 1) + 38,
          "actual_zero_control_word_identity")
    a_value = 9 * coefficients[0] + 243 * coefficients[1]
    d_value = sum(coefficient * shifted[endpoint]
                  for coefficient, endpoint in zip(coefficients, endpoints))
    common, reduced_a, reduced_d, height = reduced_data(a_value, d_value)
    precision = min(totals[endpoint] + 8 + v2(coefficient)
                    for coefficient, endpoint in zip(coefficients, endpoints))
    check(a_value == 171 and d_value == -171 * 3 ** exponent,
          "actual_zero_control_exact_combination")
    check(a_value * 3 ** exponent + d_value == 0,
          "actual_zero_control_is_really_zero")
    check(common == 171 and reduced_a == 1 and reduced_d == -3 ** 372,
          "actual_zero_control_reduction")
    check(precision == 431 and height == 590, "actual_zero_control_exact_B_H")
    check(precision < 4 * L < 2 * K0 * height * (r + 2),
          "actual_zero_control_threshold_fails")
    DETAILS["actual_base"] = {
        "r": r, "L": L, "q": q, "selected_guards": guard_table,
        "coefficient_vectors": vector_count,
        "strict_precision_example": cancellation_example,
        "zero_combination": {
            "anchor": anchor, "endpoints": list(endpoints),
            "coefficient_formulas": ["4*(y_212-1)", "-(y_209-1)/2"],
            "A": a_value, "D": "-171*3^372", "g": common,
            "B": precision, "H": height, "expression": "exactly zero",
        },
        "scope": "Only j=0 is materialized. Guards are asserted only at the selected endpoints; no full future endpoint condition or nonbase trajectory is asserted.",
    }


def main():
    constants_and_horizon()
    signed_reduction_controls()
    actual_base_controls()
    paths = (
        HERE / "SMALL_COMBINATION_CERTIFICATE.md",
        HERE / "small_combination_fragment.tex",
        HERE / "verify_small_combination.py",
        HERE / "ELIMINATION_LIMITATION.md",
        ROOT / "collatz_ordinal/parity_gap/arithmetic/SOURCES.md",
        ROOT / "collatz_ordinal/parity_gap/arithmetic/RESULTS.md",
        ROOT / "research_directions/entry-cutoff-envelope-2026-12-08/CUTOFF_ENVELOPE.md",
        ROOT / "research_directions/entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md",
    )
    result = {
        "status": "passed", "parent_component": "77de963bcc4f64dda544eea515426620cfcf52a3",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in paths},
        "primary_source": {
            "url": "https://www.numdam.org/article/CM_1994__91_3_241_0.pdf",
            "pdf_sha256": "caea575fec7e5abb1fc7c4397cbd7a5f0f76e2b81a30aeb275b7c60ad8a1d846",
            "printed_pages": [241, 242],
            "visual_inspection": "Separately performed by the lead and dynamics reviewer; recorded in review/YU_PRIMARY_CHECK.md. This checker does not repeat that visual inspection.",
        },
        "scope": [
            "Finite exact controls of coefficient reduction, full-prefix congruences, constants, guards and zero cases.",
            "The uniform certificate follows from its ordinary proof and the audited external Yu theorem, not from these controls.",
            "No certificate-existence theorem from heavy charge and no source-weight upper bound is claimed.",
            "No nonbase full source, full future endpoint, historical-suite replay, Lean replay or external peer review is asserted.",
        ],
    }
    (HERE / "small_combination_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"], "sha256": result["sha256"]}, indent=2))


if __name__ == "__main__":
    main()
