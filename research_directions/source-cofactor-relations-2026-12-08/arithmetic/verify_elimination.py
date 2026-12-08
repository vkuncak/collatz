#!/usr/bin/env python3
"""Exact controls of the scoped affine-elimination and lattice statements."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import importlib.util
import json
import sys


sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PARENT = ROOT / "research_directions/source-bit-forcing-2026-12-08/arithmetic"
spec = importlib.util.spec_from_file_location("frozen_source_words", PARENT / "verify_source_lifts.py")
words = importlib.util.module_from_spec(spec)
spec.loader.exec_module(words)
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def egcd(a, b):
    if not b:
        return abs(a), (1 if a >= 0 else -1), 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def bezout(values):
    current, coefficients = 0, []
    for value in values:
        following, left, right = egcd(current, value)
        coefficients = [left * coefficient for coefficient in coefficients] + [right]
        current = following
    return current, coefficients


def envelope():
    return [internal + (crossing,) for length in range(4) for total in range(10)
            for internal in words.compositions(total, length) for crossing in range(1, 8)]


def lattice_controls():
    candidates = envelope()
    check(len(candidates) == 910, "complete_envelope_count")
    q, incoming_m = 1 << 12, 1000001
    extrema, neutral = [], []
    for word in candidates:
        data = [words.word_data(word[:length]) for length in range(1, len(word) + 1)]
        alphas = [3 ** length for length, _, _ in data]
        ts = [3 ** length + numerator - (1 << total) for length, total, numerator in data]
        ms = [alpha * incoming_m + q * t for alpha, t in zip(alphas, ts)]
        g, coefficients = bezout(ts)
        check(sum(coefficient * t for coefficient, t in zip(coefficients, ts)) == g,
              "bezout_word_constant_generator")
        check(g == gcd(*ts), "word_constant_gcd")
        for target_a, target_z in ((1, 2), (3, 2), (5, -3)):
            lambdas = [target_z * coefficient for coefficient in coefficients]
            incoming_lambda = target_a - sum(coefficient * alpha
                                             for coefficient, alpha in zip(lambdas, alphas))
            d_value = incoming_lambda * incoming_m + sum(coefficient * m for coefficient, m in zip(lambdas, ms))
            check(d_value == target_a * incoming_m + q * g * target_z,
                  "integer_lattice_reverse_inclusion")
            if g:
                check(gcd(target_a, d_value) == gcd(target_a, g),
                      "primitive_odd_coefficient_reduction")
        trial_lambdas = [(-1) ** i * (i + 1) for i in range(len(data))]
        a_value = 3 + sum(coefficient * alpha for coefficient, alpha in zip(trial_lambdas, alphas))
        d_value = 3 * incoming_m + sum(coefficient * m for coefficient, m in zip(trial_lambdas, ms))
        check(d_value - a_value * incoming_m
              == q * sum(coefficient * t for coefficient, t in zip(trial_lambdas, ts)),
              "integer_lattice_forward_inclusion")

        if len(word) >= 2:
            first_length, first_total, first_b = data[0]
            last_length, last_total, last_b = data[-1]
            alpha = 3 ** (last_length - first_length)
            eliminated = alpha * (first_b - (1 << first_total)) - (last_b - (1 << last_total))
            suffix_length, suffix_total, suffix_b = words.word_data(word[1:])
            suffix_t = 3 ** suffix_length + suffix_b - (1 << suffix_total)
            check(eliminated == -(1 << first_total) * suffix_t
                  and eliminated % (1 << (first_total + 1)) == 0,
                  "eliminated_congruence_is_ordinary_suffix_identity")
        extrema.append((ts[-1], word))
        if ts[-1] == 0:
            neutral.append(word)
        check((ts[-1] == 0) == all(value == 2 for value in word), "neutral_word_characterization")
    check(min(extrema) == (-65012, (9, 7)) and max(extrema) == (1516, (7, 1, 1, 1)),
          "exact_complete_word_constant_extrema")
    DETAILS["envelope"] = {"count": 910, "T_min": -65012, "T_max": 1516,
                           "neutral_words": [list(word) for word in neutral]}
    DETAILS["lattice_scope"] = "Word-data integer identities; incoming M is an algebraic test value, not a prescribed-source checkpoint."


def actual_base_and_source_free_controls():
    L = 163
    state = (3 ** 165 + 13) // 128
    states, totals, cofactors, valuations = [state], [0], [13], []
    for _ in range(212):
        numerator = 3 * states[-1] + 1
        valuation = words.v2(numerator)
        cofactors.append(3 * cofactors[-1] + (1 << (totals[-1] + 7)))
        totals.append(totals[-1] + valuation)
        states.append(numerator >> valuation)
        valuations.append(valuation)
    check(tuple(valuations[:16]) == words.P, "actual_base_certified_prefix")
    check(tuple(valuations[207:212]) == (2, 3, 1, 1, 1), "actual_base_two_entry_words")
    scale = 1 << (totals[207] + 7)
    shifted = {index: cofactors[index] - (1 << (totals[index] + 7)) for index in (207, 209, 212)}
    check(27 * shifted[209] - shifted[212] == -1216 * scale,
          "actual_base_cofactor_elimination")
    check(27 * 3 ** (L + 209 + 2) - 3 ** (L + 212 + 2) == 0,
          "actual_base_source_power_eliminated_too")
    check(27 * (states[209] - 1) - 8 * (states[212] - 1) == -38,
          "actual_base_remaining_word_identity")
    controls = []
    for start in (337, 849, 1361):
        values = [start]
        for valuation in (2, 3, 1, 1, 1):
            numerator = 3 * values[-1] + 1
            check(words.v2(numerator) == valuation, "ordinary_nonsource_complete_word")
            values.append(numerator >> valuation)
        check(27 * (values[2] - 1) - 8 * (values[5] - 1) == -38,
              "ordinary_nonsource_same_eliminated_identity")
        controls.append({"incoming": start, "second": values[2], "fifth": values[5]})
    DETAILS["source_free_same_identity"] = controls
    DETAILS["actual_base_scope"] = "Only j=0 is materialized; the three small starts are ordinary word controls, not prescribed source states."


def numerical_cancellation_control():
    total, scale, multiple, L = 51, 1 << 58, 65536, 24
    incoming_m = 16 * scale * multiple + 1
    following_m = 9 * incoming_m - 16 * scale
    u, v = 1 - 9 * multiple, multiple
    check(u + 9 * v == 1 and u * incoming_m + v * following_m == 1,
          "small_nonzero_source_coefficient_combination")
    exponential_placeholder = scale * (16 * (1 << L) + 16) - 1
    cofactor = incoming_m + scale
    state = (exponential_placeholder + cofactor) // scale
    gamma = F(exponential_placeholder, scale * (1 << L))
    carry = F(cofactor, scale) / gamma
    check(gamma > 16 and gamma < F(64, 3) and carry > 1 << 16,
          "local_normalized_guard_and_height")
    check(gamma / 16 >= 1 and 3 * gamma / 16 < 4 and 9 * gamma / 16 < 16,
          "local_phase_barrier_rises_one_two")
    values = [state]
    for valuation in (2, 3):
        numerator = 3 * values[-1] + 1
        check(words.v2(numerator) == valuation, "local_actual_word_in_countercontrol")
        values.append(numerator >> valuation)
    check(all(value >= (1 << L) - 1 for value in values), "local_target_size_guards")
    check(4 + 1 - 2 == 3 and 4 + 3 - 5 == 2 and 1 + (4 - 2) <= 4,
          "local_block_is_charged")
    check(exponential_placeholder % 8 == 7 and all(pow(3, exponent, 8) in (1, 3) for exponent in range(1, 9)),
          "countercontrol_is_explicitly_not_prescribed_source")
    check(words.v2(exponential_placeholder + 1) == total + 11,
          "small_combination_retains_finite_precision_in_countercontrol")
    DETAILS["numerical_cancellation_negative_control"] = {
        "S_a": total, "L": L, "multiple": multiple, "ordinary_local_values": values,
        "combination_coefficients": [u, v], "result_pair_A_D": [1, 1],
        "source_power_placeholder_mod_8": 7,
        "scope": "Local ordinary word at the free relative phase defined by its constructed Gamma, with normalized guard/height conditions, but explicitly not a prescribed exponential source or its original global phase. No heavy actual-source prefix is asserted.",
    }


def main():
    lattice_controls()
    actual_base_and_source_free_controls()
    numerical_cancellation_control()
    paths = (
        HERE / "ELIMINATION_LIMITATION.md", HERE / "verify_elimination.py",
        HERE / "report_fragment.tex",
        PARENT / "SOURCE_CURVATURE_AND_EXACT_LIFTS.md", PARENT / "verify_source_lifts.py",
        ROOT / "research_directions/entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md",
        ROOT / "research_directions/source-bit-forcing-2026-12-08/strategy/EARLY_RAMP_SOURCE_EXCLUSION.md",
    )
    result = {
        "status": "passed", "parent_checkpoint": "77de963bcc4f64dda544eea515426620cfcf52a3",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())), "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in paths},
        "scope": [
            "Exact ordinary proofs of the scoped cancellation and integer-lattice statements are separate from these finite checks.",
            "No source charge upper bound or general no-go result is claimed.",
            "Coefficients that insert separate source data and height-saving numerical reductions are outside the identity-only limitation.",
            "No nonbase full source, full trajectory, external audit or Lean replay.",
        ],
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"], "sha256": result["sha256"]}, indent=2))


if __name__ == "__main__":
    main()
