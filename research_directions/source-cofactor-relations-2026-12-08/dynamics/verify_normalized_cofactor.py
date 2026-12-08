#!/usr/bin/env python3
"""Exact controls of normalized late-word cofactors and potential limits.

Actual prescribed-source checks use only the base j=0. High-carry
negative controls deliberately change C_0 and are labelled separately.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if not value:
        raise ValueError("zero has no finite valuation")
    value = abs(value)
    return (value & -value).bit_length() - 1


def valuation_q(value):
    return v2(value.numerator) - v2(value.denominator)


def word_data(word):
    total = numerator = 0
    for valuation in word:
        numerator = 3 * numerator + (1 << total)
        total += valuation
    return len(word), total, numerator, 3 ** len(word) + numerator - (1 << total)


def complete_residue(word):
    length, total, numerator, _ = word_data(word)
    modulus = 1 << (total + 1)
    return ((1 << total) - numerator) * pow(3 ** length, -1, modulus) % modulus


def compositions(total, length):
    if length == 0:
        if total == 0:
            yield ()
    elif length == 1:
        if total >= 1:
            yield (total,)
    else:
        for head in range(1, total - length + 2):
            for tail in compositions(total - head, length - 1):
                yield (head,) + tail


def exact_word(start, word):
    values = [start]
    for valuation in word:
        numerator = 3 * values[-1] + 1
        if v2(numerator) != valuation:
            raise AssertionError("word is not the exact actual odd-step word")
        values.append(numerator >> valuation)
    return values


def vocabulary_controls():
    internal = [word for ell in range(4) for total in range(10)
                for word in compositions(total, ell)]
    words = [word + (crossing,) for word in internal for crossing in range(1, 8)]
    check(len(internal) == 130 and len(words) == 910, "cutoff_nine_vocabulary")
    neutral = []
    largest_abs = 0
    maximum_precision = 0
    for word in words:
        length, total, numerator, target = word_data(word)
        partial = 0
        telescoped = 0
        for index, valuation in enumerate(word):
            telescoped += 3 ** (length - 1 - index) * (1 << partial) * (4 - (1 << valuation))
            partial += valuation
        check(telescoped == target, "signed_word_telescope")
        rational_endpoint = F(1)
        for valuation in word:
            rational_endpoint = (3 * rational_endpoint + 1) / (1 << valuation)
        check((1 << total) * (rational_endpoint - 1) == target,
              "independent_affine_target_from_one")
        check(length <= 4 and sum(word[:-1]) <= 9 and total <= 16,
              "short_word_domain")
        check(numerator <= 20480 and 3 ** length <= 81 and abs(target) < 1 << 16,
              "small_signed_word_target")
        largest_abs = max(largest_abs, abs(target))
        is_neutral = all(value == 2 for value in word)
        check((target == 0) == is_neutral, "neutral_word_classification")
        incoming = complete_residue(word) + (1 << (total + 1))
        states = exact_word(incoming, word)
        check((1 << total) * (states[-1] - 1)
              == 3 ** length * (states[0] - 1) + target,
              "actual_shifted_endpoint_identity")
        if is_neutral:
            neutral.append(list(word))
            check(v2(states[0] - 1) >= 2 * length + 1,
                  "neutral_incoming_precision")
            check(v2(states[-1] - 1) == v2(states[0] - 1) - 2 * length,
                  "neutral_precision_drop")
            shifted = (1 << 600) + 1
            ratio = F(3 ** length * shifted, 3 ** length * shifted)
            check(ratio == 1 and ratio.denominator == 1,
                  "neutral_reduced_height_zero_negative_control")
        else:
            leading_twos = next(i for i, value in enumerate(word) if value != 2)
            first = word[leading_twos]
            expected = 2 * leading_twos + (1 if first == 1 else 2)
            check(v2(target) == expected <= min(8, total), "first_departure_precision")
            check(v2(states[0] - 1) == expected,
                  "actual_incoming_shifted_precision")
            maximum_precision = max(maximum_precision, expected)
            # Deliberately include the odd part of T in M_a to stress gcd reduction.
            incoming_total = 400
            shifted = ((1 << 600) + 1) * (abs(target) >> v2(target))
            next_shifted = 3 ** length * shifted + (1 << (incoming_total + 7)) * target
            check(shifted % 2 == next_shifted % 2 == 1 and next_shifted > 0,
                  "positive_odd_shifted_gcd_inputs")
            ratio = F(next_shifted, 3 ** length * shifted)
            divisor = gcd(3 ** length * shifted, target)
            check(gcd(3 ** length * shifted, next_shifted) == divisor,
                  "exact_shifted_gcd")
            check(ratio.denominator == 3 ** length * shifted // divisor,
                  "exact_reduced_denominator")
            check(ratio.denominator > F(3 ** length * shifted, 1 << 16),
                  "uniform_reduced_denominator_bound")
            check(ratio.denominator > 3 ** length * (1 << (incoming_total + 6)),
                  "linear_height_after_normalization")
            check(valuation_q(ratio - 1) == incoming_total + 7 + expected,
                  "normalized_ratio_exact_precision")
    check(len(neutral) == 4 and maximum_precision == 8, "neutral_and_precision_extrema")
    check(largest_abs == 65012, "vocabulary_target_extremum")
    # Dropping the terminal oddness bit does not support the incoming-bit corollary.
    check((3 * 5 + 1) % 2 == 0 and ((3 * 5 + 1) // 2) % 2 == 0,
          "missing_terminal_bit_negative_control")
    check(v2(5 - 1) != v2(word_data((1,))[3]), "missing_terminal_bit_negative_control")
    DETAILS["vocabulary"] = {"internal_words": 130, "complete_words": 910,
                              "neutral_words": neutral, "maximum_nonzero_v2_T": maximum_precision,
                              "largest_absolute_T_in_envelope": largest_abs,
                              "scope": "All candidate complete words; not all are guarded charged blocks at one phase."}


def floor_log2_q(value):
    floor = value.numerator.bit_length() - value.denominator.bit_length()
    if floor >= 0:
        if value.numerator < value.denominator << floor:
            floor -= 1
    elif value.numerator << -floor < value.denominator:
        floor -= 1
    return floor


def neutral_run_controls():
    check(3 ** 41 < 2 ** 65, "neutral_run_kappa_bound")
    check(F(410, 17) > 24 and F(410, 17) < 25, "neutral_run_integer_rounding")
    check(F(287, 17) > 16 and F(287, 17) < 17, "neutral_run_integer_rounding")
    examples = []
    for slack, length in ((9, 24), (6, 16)):
        initial_gamma = (1 << slack) * F(127, 64)
        gammas = [initial_gamma * F(3, 4) ** i for i in range(length + 2)]
        levels = [floor_log2_q(gamma) for gamma in gammas]
        check(all(level >= 0 for level in levels[:length + 1]), "neutral_run_attained_guards")
        check(levels[length] == 0 and levels[length + 1] == -1,
              "neutral_run_sharp_free_phase_boundary")
        examples.append({"initial_slack": slack, "phase_power": "127/64",
                         "guarded_steps": length, "next_slack": levels[-1]})
    DETAILS["neutral_run_controls"] = {"examples": examples,
                                        "scope": "Free-phase formal sharpness examples, not prescribed-source trajectories."}


def trace(initial, L, word):
    values = exact_word(initial, word)
    totals, cofactors = [0], [128 * initial - 3 ** (L + 2)]
    for valuation in word:
        cofactors.append(3 * cofactors[-1] + (1 << (totals[-1] + 7)))
        totals.append(totals[-1] + valuation)
    gammas = [F(3 ** (L + i + 2), 1 << (L + 7 + total)) for i, total in enumerate(totals)]
    carry = [F((1 << L) * value, 3 ** (L + i + 2)) for i, value in enumerate(cofactors)]
    shifted = [cofactor - (1 << (total + 7)) for cofactor, total in zip(cofactors, totals)]
    potential = [e - 1 / gamma for e, gamma in zip(carry, gammas)]
    barriers = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7 for i in range(len(totals))]
    return {"values": values, "totals": totals, "cofactors": cofactors,
            "gammas": gammas, "carry": carry, "shifted": shifted,
            "potential": potential, "barriers": barriers}


def partition(data, start, cut):
    result = []
    anchor = start
    while anchor <= cut:
        end = anchor + 1
        while end <= cut and data["totals"][end] <= data["barriers"][anchor]:
            end += 1
        last = end - 1
        result.append((anchor, end, last - anchor,
                       data["barriers"][anchor] - data["totals"][last],
                       data["barriers"][last] - data["totals"][last],
                       data["barriers"][anchor] - data["totals"][anchor]))
        anchor = end
    return result


def actual_base_controls():
    L = 163
    initial = (3 ** 165 + 13) // 128
    value, word = initial, []
    while value >= (1 << L) - 1:
        numerator = 3 * value + 1
        valuation = v2(numerator)
        word.append(valuation)
        value = numerator >> valuation
    check(tuple(word[:16]) == P and len(word) == 216, "actual_base_prefix_and_boundary")
    data = trace(initial, L, word)
    check(data["cofactors"][0] == 13, "actual_base_prescribed_initial_cofactor")
    check(all(data["totals"][i] <= data["barriers"][i] for i in range(16, 216)),
          "actual_base_original_guards")
    for i in range(216):
        check(data["shifted"][i] % 2 == 1, "actual_base_shifted_oddness")
        check(data["potential"][i] == F((1 << L) * data["shifted"][i], 3 ** (L + i + 2)),
              "actual_base_exact_normalization")
        check(data["potential"][i + 1] - data["potential"][i]
              == F(4 - (1 << word[i]), 3) / data["gammas"][i],
              "actual_base_single_step_drift")
    blocks = {(a, b): (ell, undershoot, terminal, entry)
              for a, b, ell, undershoot, terminal, entry in partition(data, 16, 215)}
    records = []
    for a, b, expected_word, expected_T in ((207, 209, (2, 3), -16),
                                           (209, 212, (1, 1, 1), 38),
                                           (212, 214, (4, 2), -36)):
        following = tuple(word[a:b])
        length, total, numerator, target = word_data(following)
        ell, undershoot, terminal, entry = blocks[(a, b)]
        check(following == expected_word and target == expected_T, "actual_base_charged_word_targets")
        check(ell <= 3 and ell + undershoot <= 4 and terminal <= 5 and entry <= 9,
              "actual_base_completed_charge_class")
        difference = data["potential"][b] - data["potential"][a]
        check(difference == F(target, 3 ** length) / data["gammas"][a],
              "actual_base_complete_word_drift")
        residual = (1 << total) - numerator - 3 ** length * data["values"][a]
        check(residual % (1 << (total + 1)) == 0, "actual_base_zero_terminal_odd_residue")
        check(v2(data["values"][a] - 1) == v2(target), "actual_base_first_departure_bits")
        records.append({"anchors": [a, b], "word": list(following), "T": target,
                        "terminal_weight": WEIGHTS[terminal],
                        "X_drift_sign": 1 if difference > 0 else -1,
                        "positive_X_at_both_ends": data["potential"][a] > 0 and data["potential"][b] > 0})
    DETAILS["actual_prescribed_base"] = {"r": 4, "L": L, "C0": 13,
                                         "guarded_range": [16, 215], "full_declared_q": 263,
                                         "charged_examples": records,
                                         "scope": "Opposite X drifts on actual prescribed-source guarded blocks; not high-carry logarithmic counterexamples."}
    return initial, word, data


def high_carry_translation_controls(initial, word, base):
    L = 163
    records = []
    for a, b in ((207, 209), (209, 212), (212, 214)):
        total = base["totals"][b]
        alternative_initial = initial + (1 << (total + 1))
        data = trace(alternative_initial, L, word[:b])
        eta = F(1 << (L + total + 8), 3 ** (L + 2))
        check(data["cofactors"][0] == 13 + (1 << (total + 8)) != 13,
              "translated_source_explicitly_changes_C0")
        for i in range(b + 1):
            check(data["carry"][i] == base["carry"][i] + eta,
                  "exact_carry_translation")
            check(data["potential"][i] == base["potential"][i] + eta,
                  "exact_X_translation")
            check(data["gammas"][i] == base["gammas"][i],
                  "original_coefficients_unchanged_in_control")
        check(all(data["totals"][i] <= data["barriers"][i] for i in range(16, b + 1)),
              "translated_control_original_guards")
        check(data["carry"][a] > 1 << 16 and data["potential"][a] > 0 and data["potential"][b] > 0,
              "translated_control_high_positive_carry")
        length, total_word, numerator, target = word_data(word[a:b])
        difference = data["potential"][b] - data["potential"][a]
        check(difference == base["potential"][b] - base["potential"][a],
              "translated_control_preserves_signed_drift")
        check((difference > 0) == (target > 0), "positive_log_domain_both_drift_signs")
        block_carry = data["carry"][b] - data["carry"][a]
        check(0 < block_carry < F(1, 3) and abs(difference) < F(4, 3),
              "high_carry_small_absolute_change")
        ratio = data["potential"][b] / data["potential"][a]
        divisor = gcd(3 ** length * data["shifted"][a], target)
        check(ratio.denominator == 3 ** length * data["shifted"][a] // divisor,
              "high_carry_reduced_ratio_gcd")
        check(ratio.denominator > 3 ** length * (1 << (data["totals"][a] + 6)),
              "high_carry_original_scale_height_bound")
        records.append({"anchors": [a, b], "source_bit_length": alternative_initial.bit_length(),
                        "C0_bit_length": data["cofactors"][0].bit_length(),
                        "T": target, "log_X_drift_sign": 1 if ratio > 1 else -1,
                        "reduced_ratio_denominator_bits": ratio.denominator.bit_length(),
                        "not_prescribed_source_for_retained_L": True})
    DETAILS["translated_high_carry_controls"] = {
        "examples": records,
        "scope": "Actual odd trajectories with preserved word, original Gamma and target at L=163, but explicitly different initial cofactor C0. No disjointness from sources at other L is asserted; these are not prescribed-source counterexamples."}


def neutral_high_carry_control(base_word):
    L = 163
    a, b = 207, 210
    word = tuple(base_word[:a]) + (2, 2, 2)
    length, total, _, _ = word_data(word)
    check(length == 210 and total == 421, "neutral_full_word_parameters")
    residue = complete_residue(word)
    initial = residue + (1 << (total + 1))
    data = trace(initial, L, word)
    check(data["cofactors"][0] > 0 and data["cofactors"][0] % 2 == 1
          and data["cofactors"][0] != 13, "neutral_control_explicitly_different_source")
    check(tuple(word[:16]) == P and all(data["totals"][i] <= data["barriers"][i]
                                       for i in range(16, b + 1)),
          "neutral_control_full_prefix_and_guards")
    blocks = {(start, stop): (ell, undershoot, terminal, entry)
              for start, stop, ell, undershoot, terminal, entry in partition(data, 16, b)}
    ell, undershoot, terminal, entry = blocks[(a, b)]
    check((ell, undershoot, terminal, entry) == (2, 0, 3, 4),
          "neutral_control_completed_charge_data")
    check(WEIGHTS[terminal] == 44592 > 0, "neutral_control_positive_charge")
    check(data["carry"][a] > 1 << 16 and data["potential"][a] > 0,
          "neutral_control_high_positive_potential")
    check(data["potential"][a] == data["potential"][b],
          "zero_log_potential_positive_charge_negative_control")
    check(data["carry"][b] > data["carry"][a], "neutral_control_carry_still_increases")
    following = word[a:b]
    k, V, numerator, target = word_data(following)
    residual = (1 << V) - numerator - 3 ** k * data["values"][a]
    check(target == 0 and residual % (1 << (V + 1)) == 0,
          "neutral_control_full_terminal_odd_congruence")
    DETAILS["neutral_high_carry_control"] = {
        "L": L, "anchors": [a, b], "word": [2, 2, 2],
        "total_full_word": total, "length_full_word": length,
        "source_recipe": "complete_residue(base_word[:207]+(2,2,2)) + 2^422",
        "source_bit_length": initial.bit_length(),
        "C0_bit_length": data["cofactors"][0].bit_length(),
        "entry_slack": entry, "terminal_slack": terminal, "weight": WEIGHTS[terminal],
        "normalized_ratio": "1", "not_prescribed_source_for_retained_L": True,
        "scope": "Exact actual integer word with original L=163, target, coefficients and high carry; C0=13/source membership at that retained L is deliberately violated, and the full future q/n endpoint contract is not asserted."}


def main():
    vocabulary_controls()
    neutral_run_controls()
    initial, word, base = actual_base_controls()
    high_carry_translation_controls(initial, word, base)
    neutral_high_carry_control(word)
    inputs = [
        HERE / "NORMALIZED_COFACTOR_POTENTIAL.md",
        HERE / "verify_normalized_cofactor.py",
        HERE / "report_fragment.tex",
        ROOT / "research_directions/entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md",
        ROOT / "research_directions/source-bit-forcing-2026-12-08/arithmetic/SOURCE_CURVATURE_AND_EXACT_LIFTS.md",
        ROOT / "research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md",
        ROOT / "research_directions/source-carry-upper-bound-2026-12-08/arithmetic/ADJACENT_COFACTOR_UPPER_CERTIFICATE.md",
    ]
    receipt = {
        "status": "passed", "date": "2026-12-08",
        "parent_research": "77de963bcc4f64dda544eea515426620cfcf52a3",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in inputs},
        "scope": [
            "Uniform statements have ordinary proofs separate from finite controls.",
            "All 910 complete-word candidates are arithmetic controls, not claimed to be guarded charged words at one phase.",
            "The prescribed actual source is materialized only for j=0, guarded through 215, not its full declared q.",
            "High-carry negative controls explicitly change C0 and do not refute prescribed-source hypotheses.",
            "The natural normalized log potential and its ordinary reduced height are audited; no impossibility theorem for all source-dependent potentials.",
            "No actual-source occupation bound, high-bit forcing theorem, or Collatz contradiction is proved.",
            "No frozen suite, historical suite, full nonbase source, Lean replay or external peer review."]}
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": receipt["assertions"],
                      "categories": receipt["categories"], "details": DETAILS}, indent=2))


if __name__ == "__main__":
    main()
