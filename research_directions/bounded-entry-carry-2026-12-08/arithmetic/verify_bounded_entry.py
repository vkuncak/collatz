#!/usr/bin/env python3
"""Fresh bounded-entry controls; no old receipt or nonbase trajectory replay."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
LAMBDA = F(211, 19440)
C1 = F(869, 9720)
COUNTS = Counter()
DETAILS = {}
PHASES = (F(1), F(1025, 1024), F(9, 8), F(3, 2), F(31, 16), F(127, 64))


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if not value:
        raise ValueError("v2 requires nonzero input")
    return (abs(value) & -abs(value)).bit_length() - 1


def floor_log2_q(value):
    k = value.numerator.bit_length() - value.denominator.bit_length()
    if k >= 0:
        if value.numerator < value.denominator << k:
            k -= 1
    elif value.numerator << -k < value.denominator:
        k -= 1
    return k


def a_ell(ell):
    return F(2, 3 * (1 << ell)) * (1 - F(2, 3) ** ell)


def rho(depth):
    if depth < 7:
        raise ValueError("The proved rho formula requires depth >= 7")
    return (C1 + F(1, 3 * (1 << (depth + 1)))) / depth


def compositions_length(total, length):
    if length == 0:
        if total == 0:
            yield ()
    elif length == 1:
        if total >= 1:
            yield (total,)
    else:
        for first in range(1, total - length + 2):
            for rest in compositions_length(total - first, length - 1):
                yield (first,) + rest


def relative_profile(entry, phase, word):
    totals = [0]
    gammas = [(1 << entry) * phase]
    barriers = [entry]
    power = phase
    for value in word:
        totals.append(totals[-1] + value)
        gammas.append(gammas[-1] * 3 / (1 << value))
        power *= 3
        barriers.append(entry + floor_log2_q(power))
    return totals, barriers, gammas


def partition(totals, barriers, start, cut):
    blocks = []
    anchor = start
    while anchor <= cut:
        end = anchor + 1
        while end <= cut and totals[end] <= barriers[anchor]:
            end += 1
        terminal = end - 1
        ell = terminal - anchor
        undershoot = barriers[anchor] - totals[terminal]
        level = barriers[terminal] - totals[terminal]
        entry = barriers[anchor] - totals[anchor]
        blocks.append((anchor, end, ell, undershoot, level, entry))
        anchor = end
    return blocks


def ledger_control(totals, barriers, gammas, start, cut, depth, category):
    pieces = partition(totals, barriers, start, cut)
    low = deep = deep_drop = 0
    exact_deep_excess = F(0)
    increments = [F(1, 3) / g for g in gammas]
    cheap_sum = F(0)
    charged_low_count = 0
    for anchor, end, ell, undershoot, level, entry in pieces:
        cost = sum(increments[anchor:end], F(0))
        charged = ell <= 3 and undershoot + ell <= 4 and level <= 5
        if charged:
            if entry <= depth:
                low += WEIGHTS[level]
                charged_low_count += 1
            else:
                deep += WEIGHTS[level]
                deep_drop += entry - level
                exact_deep_excess += max(F(0), cost - LAMBDA * (ell + 1))
        else:
            check(cost <= LAMBDA * (ell + 1), category + "_cheap_blocks")
        cheap_sum += LAMBDA * (ell + 1)
    budget = barriers[cut] - totals[start] - (cut - start)
    downward = sum(max(0, totals[i] - totals[i-1] - barriers[i] + barriers[i-1])
                   for i in range(start + 1, cut + 1))
    exposed = sum(increments[start+1:cut+1], F(0))
    check(deep_drop <= downward <= budget, category + "_disjoint_variation")
    check(deep <= F(WEIGHTS[1], depth) * budget, category + "_fixed_weight_bound")
    check(exact_deep_excess <= rho(depth) * budget, category + "_actual_excess_bound")
    upper = cheap_sum + F(low, 311040) + rho(depth) * budget - increments[start]
    check(exposed <= upper, category + "_hybrid_ledger")
    return {"W_low": low, "W_deep": deep, "B_low": charged_low_count,
            "V": budget, "deep_drop": deep_drop, "exposed": exposed}


def constants_controls():
    check(LAMBDA == F(3376, 311040), "ledger_constants")
    check(C1 == F(1, 9) - 2 * LAMBDA, "ledger_constants")
    check(rho(7) == F(28213, 2177280), "ledger_constants")
    expected_gaps = (0, 28352, 15984, 56036, 15543)
    for level in range(1, 6):
        gap = 5 * (WEIGHTS[1] - WEIGHTS[level]) - WEIGHTS[1] * (level - 1)
        check(gap == expected_gaps[level-1] and gap >= 0, "fixed_weight_six_level_comparison")
    for depth in range(5, 129):
        for level in range(1, 6):
            check(F(WEIGHTS[level], depth + 1 - level) <= F(WEIGHTS[1], depth),
                  "fixed_weight_six_level_comparison")
        check(F(WEIGHTS[1], depth) <= F(WEIGHTS[0], depth + 1), "fixed_weight_improvement")
    branches = ((1, 1, F(1), F(869, 9720), 0),
                (1, 2, F(3, 4), F(599, 9720), 32267),
                (2, 3, F(1), F(389, 6480), 7526),
                (2, 4, F(9, 16), F(253, 12960), 67513),
                (3, 4, F(1), F(37, 2430), 76865),
                (3, 5, F(27, 32), F(943, 155520), 68602))
    for ell, rise, phase_cap, constant, expected in branches:
        check(phase_cap == min(F(1), F(3 ** ell, 1 << rise)), "six_phase_branches")
        check(constant == phase_cap * a_ell(ell) - LAMBDA * (ell + 1), "six_phase_branches")
        gap = 7 * (C1 - constant) - (rise - 1) * (C1 + F(1, 768))
        check(gap * 311040 == expected and gap >= 0, "six_phase_cross_products")
        for depth in range(7, 129):
            epsilon = F(1, 3 * (1 << (depth + 1)))
            ratios = []
            for undershoot in range(5 - ell):
                level = rise + undershoot
                if level > 5:
                    continue
                numerator = phase_cap * (epsilon + a_ell(ell) / (1 << undershoot)) - LAMBDA * (ell + 1)
                ratio = max(F(0), numerator) / (depth + 1 - level)
                check(ratio <= rho(depth), "six_branch_rho_envelope")
                ratios.append(ratio)
            check(all(a >= b for a, b in zip(ratios, ratios[1:])), "undershoot_monotonicity")
    lower_slope, lower_constant = F(34703, 1800000), -F(12194703, 1800000)
    upper_slope = F(3, 4) * LAMBDA + F(512, 311040) + rho(7) * F(249, 340)
    upper_constant = LAMBDA - rho(7) * F(122, 5)
    gap_slope, gap_constant = lower_slope - upper_slope, lower_constant - upper_constant
    check(gap_slope == F(292199, 92534400000), "fixed_depth_contradiction_threshold")
    check(gap_constant == -F(489095401, 75600000), "fixed_depth_contradiction_threshold")
    check(-gap_constant / gap_slope == F(598652770824, 292199), "fixed_depth_contradiction_threshold")
    check(gap_slope * 2048785 + gap_constant == F(157391, 92534400000), "fixed_depth_contradiction_threshold")
    check(gap_slope * 2048784 + gap_constant <= 0, "fixed_depth_contradiction_threshold")
    check(F(100304, 196) == 512 - F(12, 49), "unweighted_source_target")
    L12 = 2 * 3 ** 12 + 1
    check(L12 == 1062883 and 17 * L12 // 8 - 16 == 2258610, "nonbase_size_comparison")
    check(F(WEIGHTS[1] * 249, 340) == F(4958088, 85), "growing_cutoff_constants")
    check(4958088 < 85 * (1 << 16), "growing_cutoff_constants")
    small_extra = F(1, 311040 * (1 << 38))
    check(F(3353, 176175000) > small_extra, "growing_cutoff_m29_margin")
    check(F(25363, 1409400000) > 356538 * small_extra, "growing_cutoff_m29_margin")
    DETAILS["rho7"] = str(rho(7))
    DETAILS["first_positive_fixed_depth_m"] = 2048785


def formal_block_controls():
    records = 0
    for phase in PHASES:
        for ell in range(4):
            for undershoot in range(5 - ell):
                totals_to_try = (0,) if ell == 0 else range(ell, ell + 12)
                for internal_total in totals_to_try:
                    entry = internal_total + undershoot
                    for word in compositions_length(internal_total, ell):
                        totals, barriers, gammas = relative_profile(entry, phase, word)
                        rise = barriers[-1] - entry
                        level = rise + undershoot
                        cost = sum((F(1, 3) / g for g in gammas), F(0))
                        qbound = (F(1, 3 * (1 << entry)) + a_ell(ell) / (1 << undershoot)) / phase
                        check(all(s <= u for s, u in zip(totals, barriers)), "formal_block_guards")
                        check(cost <= qbound, "exact_entry_block_budget")
                        check(level <= 6, "formal_eligible_terminal_level")
                        if level <= 5:
                            check(cost <= LAMBDA * (ell + 1) + F(WEIGHTS[level], 311040),
                                  "old_fixed_terminal_price")
                        else:
                            check(cost <= LAMBDA * (ell + 1), "uncharged_level_six")
                        if ell >= 1:
                            extremal = (internal_total - ell + 1,) + (1,) * (ell - 1)
                            _, _, extreme_gammas = relative_profile(entry, phase, extremal)
                            check(sum((F(1, 3) / g for g in extreme_gammas), F(0)) == qbound,
                                  "formal_block_budget_attainment")
                        for depth in (5, 7, 8, 12):
                            if level <= 5 and entry >= depth + 1:
                                check(ell >= 1 and level >= 1 and entry > level, "deep_internal_drop")
                                check(WEIGHTS[level] <= F(WEIGHTS[1], depth) * (entry - level),
                                      "formal_fixed_weight_charge")
                                if depth >= 7:
                                    check(cost <= LAMBDA * (ell + 1) + rho(depth) * (entry - level),
                                          "formal_actual_excess_charge")
                        records += 1
    DETAILS["positive_formal_blocks"] = records


def relative_profile_controls():
    accepted = 0
    for phase in (F(1), F(9, 8), F(3, 2), F(31, 16)):
        for entry in (0, 1, 3, 5, 7, 8, 12):
            for word in product(range(1, 5), repeat=4):
                totals, barriers, gammas = relative_profile(entry, phase, word)
                if any(s > u for s, u in zip(totals, barriers)):
                    continue
                for depth in (7, 8, 16):
                    ledger_control(totals, barriers, gammas, 0, 4, depth, "relative_profile")
                accepted += 1
    DETAILS["guarded_relative_profiles"] = accepted
    DETAILS["relative_profile_scope"] = "Formal arbitrary-phase profiles with original relative coefficient carried through every block; not prescribed-source trajectories."


def negative_and_vocabulary_controls():
    failures = []
    for depth in (5, 6):
        entry = depth + 1
        totals, barriers, gammas = relative_profile(entry, F(1025, 1024), (entry - 1, 1))
        cost = sum((F(1, 3) / g for g in gammas), F(0))
        level = barriers[-1] - totals[-1]
        trial_rho = (C1 + F(1, 3 * (1 << (depth + 1)))) / depth
        check(cost > 3 * LAMBDA + trial_rho * (entry - level), "rho_lower_depth_negative_control")
        failures.append({"D": depth, "entry": entry, "phase_power": "1025/1024", "word": [entry-1, 1], "terminal": level})
    totals, barriers, gammas = relative_profile(8, F(1), (8,))
    record = ledger_control(totals, barriers, gammas, 0, 1, 7, "fixed_weight_negative_example")
    check(F(record["W_deep"], 311040) > rho(7) * record["V"], "fixed_weights_are_not_actual_excess")
    for depth in range(1, 33):
        formula = sum(comb(depth, ell) for ell in range(4))
        check(formula * 6 == depth ** 3 + 5 * depth + 6, "internal_vocabulary_polynomial")
    enumerated = sum(1 for ell in range(4) for total in range(8)
                     for _ in compositions_length(total, ell))
    check(enumerated == 64 and 7 * enumerated == 448, "depth_seven_vocabulary")
    for phase in PHASES:
        for ell in range(4):
            rise = floor_log2_q(phase * 3 ** ell)
            next_rise = floor_log2_q(phase * 3 ** (ell + 1))
            for undershoot in range(5 - ell):
                level = rise + undershoot
                if level > 5:
                    continue
                for crossing in range(1, 13):
                    next_level = next_rise + undershoot - crossing
                    if next_level >= 0:
                        check(crossing <= 7, "guarded_crossing_vocabulary")
    _, next_barriers, _ = relative_profile(0, F(1), (8,))
    check(8 > 7 and next_barriers[1] - 8 < 0, "unguarded_final_crossing_negative_control")
    DETAILS["invalid_D_formula_examples"] = failures


@lru_cache(maxsize=None)
def source_mod(parameter, bits):
    r = 4 + (1 << 54) * parameter
    exponent = (2 * pow(3, r, 1 << (bits + 4)) + 3) % (1 << (bits + 5))
    numerator = (pow(3, exponent, 1 << (bits + 7)) + 13) % (1 << (bits + 7))
    if numerator % 128:
        raise AssertionError("source residue integrality")
    return numerator // 128


def complete_residue(word):
    total = numerator = 0
    for valuation in word:
        numerator = 3 * numerator + (1 << total)
        total += valuation
    modulus = 1 << (total + 1)
    return ((1 << total) - numerator) * pow(3 ** len(word), -1, modulus) % modulus


def precision_controls():
    for r in range(4, 129):
        L = 2 * 3 ** r + 1
        for depth in (7, r):
            lower = (L - 2 * depth - 59) // 2
            check(lower == 3 ** r - depth - 29 and lower >= r, "moving_precision_integer_bounds")
            check(F(L, 2) - 32 > depth, "first_anchor_not_bounded")
        check(F(3 * (L + 19), 2).denominator == 1, "odd_L_precision_rounding")
    DETAILS["precision_comparison_r_range"] = [4, 128]
    DETAILS["precision_comparison_scope"] = "Elementary integer inequalities only; these are not full sources for r>4."


def actual_base_controls():
    L = 163
    source = (3 ** (L + 2) + 13) // 128
    target = (1 << L) - 1
    states, totals, word = [source], [0], []
    while states[-1] >= target:
        raw = 3 * states[-1] + 1
        value = v2(raw)
        word.append(value)
        totals.append(totals[-1] + value)
        states.append(raw >> value)
    check(tuple(word[:16]) == P and len(word) == 216, "actual_base_prefix_and_guard_boundary")
    barriers = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7 for i in range(len(states))]
    gammas = [F(3 ** (L + i + 2), 1 << (L + 7 + totals[i])) for i in range(len(states))]
    for cut in range(16, 216):
        for depth in (7, 8, 16):
            record = ledger_control(totals, barriers, gammas, 16, cut, depth, "actual_base")
    final = ledger_control(totals, barriers, gammas, 16, 215, 7, "actual_base_final")
    check(final["W_low"] == 181340 and final["W_deep"] == 0 and final["V"] == 182,
          "actual_base_final_ledger")
    bounded_anchors = []
    for anchor, end, ell, undershoot, level, entry in partition(totals, barriers, 16, 215):
        if ell <= 3 and undershoot + ell <= 4 and level <= 5 and entry <= 7:
            bounded_anchors.append(anchor)
            depth = totals[anchor] - 51
            check(anchor >= 17 and depth >= 45, "actual_base_bounded_anchor_precision")
            residue = complete_residue(tuple(word[:anchor]))
            check(source_mod(0, totals[anchor] + 1) == residue, "actual_base_zero_inverse_parameter")
            # The isometry excludes each alternative lift to a one bit;
            # all prior inverse bits are zero for ordinary j=0.
            for bit in range(depth):
                bits = 53 + bit
                check(source_mod(1 << bit, bits) != residue % (1 << bits),
                      "actual_base_zero_high_inverse_bits")
    DETAILS["actual_base"] = {"r": 4, "L": L, "guarded_cuts": [16, 215],
                               "cut_count": 200, "not_the_declared_full_cut": True,
                               "final_W_low": final["W_low"], "final_W_deep": final["W_deep"],
                               "final_V": final["V"], "bounded_charged_anchors": bounded_anchors}


def main():
    constants_controls()
    formal_block_controls()
    relative_profile_controls()
    negative_and_vocabulary_controls()
    precision_controls()
    actual_base_controls()
    dependencies = [
        HERE / "WEIGHTED_DEEP_ENTRY_AND_BOUNDED_VOCABULARY.md",
        HERE / "verify_bounded_entry.py",
        HERE / "report_fragment.tex",
        ROOT / "research_directions/changing-slack-renewals-2026-12-08/renewal/CHANGING_SLACK_MECHANICAL_TAILS.md",
        ROOT / "research_directions/changing-slack-renewals-2026-12-08/arithmetic/SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md",
        ROOT / "research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md",
        ROOT / "research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md",
        ROOT / "research_directions/source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md",
    ]
    receipt = {"status": "passed", "parent_research": "29954f07112df5041d64955940ec773968b32b8e",
               "provenance": "Fresh reconstruction and execution; no unavailable old receipt count reused.",
               "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
               "details": DETAILS,
               "sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in dependencies},
               "scope": ["Ordinary proofs are separate from finite controls.",
                         "Formal phase profiles are not prescribed-source trajectories.",
                         "Only r=4 is materialized; 200 guarded cuts are not the full declared q.",
                         "Actual carry excess and old fixed weights are tested separately.",
                         "Moving inverse precision generalizes an inherited lemma; the source-count/high-bit bridge remains open.",
                         "No historical suite, Lean replay, new deep external input or external peer review."]}
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": receipt["assertions"], "details": DETAILS,
                      "categories": receipt["categories"]}, indent=2))


if __name__ == "__main__":
    main()
