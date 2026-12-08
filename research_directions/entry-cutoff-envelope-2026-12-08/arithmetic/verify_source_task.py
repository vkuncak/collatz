#!/usr/bin/env python3
"""Exact cutoff-nine, endpoint-filter and evolving-cofactor controls."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import importlib.util
import json
import sys


sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PARENT = ROOT / "research_directions/source-bit-forcing-2026-12-08/arithmetic"
spec = importlib.util.spec_from_file_location("frozen_source_lifts", PARENT / "verify_source_lifts.py")
source = importlib.util.module_from_spec(spec)
spec.loader.exec_module(source)
COUNTS = Counter()
DETAILS = {}
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
CHARGE_DENOMINATOR = 192 * max(WEIGHTS)


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def words():
    internal = [word for length in range(4) for total in range(10)
                for word in source.compositions(total, length)]
    complete = [word + (crossing,) for word in internal for crossing in range(1, 8)]
    return internal, complete


def constants_and_precision():
    internal, complete = words()
    check(len(internal) == sum(comb(9, k) for k in range(4)) == 130,
          "cutoff_nine_internal_envelope")
    check(len(complete) == 910 and max(map(sum, complete)) == 16,
          "guarded_complete_envelope")
    check(source.D55 % (1 << 16) == 8443, "common_source_unit_sixteen_bits")
    check(F(100304, 48) == F(6269, 3) < 2100, "cutoff_nine_count_implication")
    for sigma in range(6):
        for step in (1, 2):
            check(sigma + step <= 7, "guarded_crossing_bound_independent_of_cutoff")
    for r in range(4, 65):
        check(3 ** r - 38 >= r, "ordinary_precision_comparison")
    for j in (1, 2, 3, 100, (1 << 100) + 7):
        check(j.bit_length() <= j < 4 + (1 << 54) * j,
              "ordinary_parameter_bit_length")
    check(CHARGE_DENOMINATOR == 19258368, "completed_charge_denominator")
    needed = (1 << 16) * CHARGE_DENOMINATOR
    check(needed == 1262116405248, "height_carry_threshold")
    check(2100 * 601007860 - 100304 - needed == 448,
          "heavy_prefix_threshold_positive")
    check(2100 * 601007859 - 100304 < needed, "heavy_prefix_threshold_previous_integer")
    check(17 * (2 * 3 ** 18 + 1) // 8 - 16 == 1646537064 > 601007860,
          "nonbase_size_comparison")
    DETAILS["vocabulary"] = {"internal": len(internal), "complete": len(complete), "max_total": 16}
    DETAILS["precision_controls_scope"] = "Integer comparisons only; no source integer is constructed for these r values."


def complete_word_cylinder_controls():
    actual = (3 ** 165 + 13) // 128
    prefix = []
    for _ in range(207):
        numerator = 3 * actual + 1
        valuation = source.v2(numerator)
        prefix.append(valuation)
        actual = numerator >> valuation
    prefix = tuple(prefix)
    length, total, bp = source.word_data(prefix)
    depth = total - 51
    cofactor = 13 * 3 ** length + 128 * bp
    check(prefix[:16] == source.P and depth == 364, "actual_base_incoming_prefix")
    _, complete = words()
    for following in complete:
        k, valuation_total, numerator = source.word_data(following)
        residual = (1 << valuation_total) - numerator - 3 ** k * actual
        lift = (pow(8443 * 3 ** (length + k), -1, 1 << valuation_total)
                * (residual // 2)) % (1 << valuation_total)
        parameter = (1 << depth) * lift
        bits = total + valuation_total + 1
        source_residue = source.source_mod(parameter, bits)
        check(source.word_holds(source_residue, prefix + following),
              "cutoff_nine_complete_source_word")
        d_value = 3 ** k * cofactor + (1 << (total + 7)) * (numerator - (1 << valuation_total))
        modulus = 1 << (total + valuation_total + 8)
        leading_source_power = (128 * source_residue - 13) % modulus
        check((3 ** (length + k) * leading_source_power + d_value) % modulus == 0,
              "full_cofactor_terminal_odd_modulus")
    DETAILS["source_cylinder_controls"] = {
        "incoming_base_anchor": 207, "incoming_inverse_depth": depth,
        "candidate_words": len(complete),
        "scope": "Exact finite source cylinders, not moving shallow or guarded realizations at their new parameter.",
        "nonbase_full_sources_materialized": 0,
    }


def suffix_interval_negative_control():
    start, length, total = 23, 2, 5
    barriers = (2, 4, 5)
    permitted = []
    endpoints = []
    for word in source.compositions(total, length):
        if word[0] <= barriers[1]:
            _, _, numerator = source.word_data(word)
            permitted.append(word)
            endpoints.append(F(3 ** length * start + numerator, 1 << total))
    check(permitted == [(1, 4), (2, 3), (3, 2), (4, 1)], "suffix_countercontrol_word_list")
    check(endpoints == [F(53, 8), F(107, 16), F(109, 16), F(113, 16)],
          "suffix_countercontrol_exact_endpoints")
    multiplier = F(3 ** length, 1 << total)
    minimum = multiplier * (start + 1) - F(1, 1 << (total - length))
    maximum = multiplier * start + multiplier / 3 + F(1, 1 << (total - barriers[1]))
    check(minimum == min(endpoints) and maximum == max(endpoints),
          "inherited_extrema_specialization")
    check(minimum < 7 < maximum and 7 % 6 in (1, 5) and F(7) not in endpoints,
          "interval_arithmetic_filter_not_exact_suffix_feasibility")
    DETAILS["suffix_negative_control"] = {
        "incoming_odd_value": start, "length": length, "total": total,
        "relative_barriers": list(barriers), "words": [list(w) for w in permitted],
        "endpoints": [str(value) for value in endpoints], "unattained_admissible_integer": 7,
        "scope": "Small formal relative profile, not a prescribed-source trajectory.",
    }


def formal_completed_charge_controls():
    L, p = 163, 16
    n = 17 * L // 8
    m = n - p
    q = p + 3 * m // 4
    U = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7 for i in range(q + 1)]
    totals = [0]
    for valuation in source.P:
        totals.append(totals[-1] + valuation)
    for index in range(p + 1, q + 1):
        totals.append(min(totals[-1] + 3, U[index]))
    check(all(totals[i] < totals[i + 1] for i in range(q))
          and all(totals[i] <= U[i] for i in range(q + 1)), "formal_profile_positive_and_guarded")
    cofactors = [13]
    for total in totals[:-1]:
        cofactors.append(3 * cofactors[-1] + (1 << (total + 7)))
    carries = [F((1 << L) * cofactors[i], 3 ** (L + i + 2)) for i in range(q + 1)]
    anchor = p
    charge = count = 0
    for index in range(p + 1, q + 1):
        if totals[index] > U[anchor]:
            terminal = index - 1
            ell = terminal - anchor
            undershoot = U[anchor] - totals[terminal]
            sigma = U[terminal] - totals[terminal]
            entry = U[anchor] - totals[anchor]
            if entry <= 9 and ell <= 3 and undershoot + ell <= 4 and 0 <= sigma <= 5:
                charge += WEIGHTS[sigma]
                count += 1
                check(carries[terminal + 1] - carries[terminal] > F(1, 192),
                      "formal_charged_terminal_carry_lower_bound")
            anchor = index
        if charge:
            check(carries[index] > F(charge, CHARGE_DENOMINATOR),
                  "formal_completed_charge_to_carry")
    check(count > 0 and charge <= count * 100304, "formal_completed_charge_weight_cap")
    DETAILS["formal_charge_profile"] = {
        "L": L, "cut": q, "charged_blocks_completed": count, "completed_weight": charge,
        "carry_numerator_bits": carries[-1].numerator.bit_length(),
        "carry_denominator_bits": carries[-1].denominator.bit_length(),
        "scope": "Original coefficient/cofactor with a chosen guarded formal continuation after P; actualness is not asserted after P.",
    }


def height_algebra_controls():
    _, complete = words()
    configurations = ((0, F(1), 65536), (7, F(3, 2), 65536),
                      (51, F(511, 2), 65537), (100, F(1), 1 << 20))
    for total, gamma, lower_carry in configurations:
        scaled = (1 << (total + 7)) * gamma * lower_carry
        check(scaled.denominator == 1 and scaled.numerator % 2 == 0,
              "height_control_normalization")
        cofactor = scaled.numerator + 1
        carry = F(cofactor, 1 << (total + 7)) / gamma
        check(carry >= 1 << 16 and gamma >= 1, "height_control_hypotheses")
        for word in complete:
            length, value_total, numerator = source.word_data(word)
            d_value = 3 ** length * cofactor + (1 << (total + 7)) * (numerator - (1 << value_total))
            check(d_value % 2 == 1 and d_value > (1 << (total + 8)) * carry
                  and d_value > 1 << (total + 24), "direct_late_target_sign_and_height")
    DETAILS["height_algebra_controls"] = {
        "configuration_count": len(configurations), "words_per_configuration": len(complete),
        "scope": "Algebraic inputs satisfying the theorem's normalized inequalities; not asserted to be full source profiles.",
    }


def main():
    constants_and_precision()
    complete_word_cylinder_controls()
    suffix_interval_negative_control()
    formal_completed_charge_controls()
    height_algebra_controls()
    sources = (
        HERE / "ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md",
        HERE / "verify_source_task.py",
        HERE / "report_fragment.tex",
        HERE.parent / "CUTOFF_ENVELOPE.md",
        PARENT / "SOURCE_CURVATURE_AND_EXACT_LIFTS.md",
        PARENT / "verify_source_lifts.py",
        ROOT / "research_directions/source-bit-forcing-2026-12-08/strategy/EARLY_RAMP_SOURCE_EXCLUSION.md",
        ROOT / "research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md",
        ROOT / "research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md",
    )
    result = {
        "status": "passed", "parent_checkpoint": "d47c63095e608ea2668aef52ec867f17a90574c1",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in sources},
        "scope": [
            "Ordinary cofactor-height proof is separate from finite controls.",
            "The endpoint extrema are an inherited specialization; interval compatibility does not imply exact suffix feasibility.",
            "The 910 complete source-cylinder checks do not assert moving shallow-state or guard realizations.",
            "The formal carry profile and normalized height controls are not actual nonbase trajectories.",
            "No nonbase full source, Lean replay, external audit or source weight upper bound is claimed.",
        ],
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"], "sha256": result["sha256"]}, indent=2))


if __name__ == "__main__":
    main()
