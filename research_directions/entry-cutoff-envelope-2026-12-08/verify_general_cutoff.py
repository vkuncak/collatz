#!/usr/bin/env python3
"""Focused exact controls for the general-D first-block max envelope."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
LAMBDA = F(211, 19440)
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


@lru_cache(maxsize=None)
def a_ell(ell):
    return F(2, 3 * (1 << ell)) * (1 - F(2, 3) ** ell)


@lru_cache(maxsize=None)
def rho(depth):
    if depth < 7:
        raise ValueError("The inherited price is proved only for D>=7")
    return (F(869, 9720) + F(1, 3 * (1 << (depth + 1)))) / depth


def floor_log2_q(value):
    k = value.numerator.bit_length() - value.denominator.bit_length()
    if k >= 0:
        if value.numerator < value.denominator << k:
            k -= 1
    elif value.numerator << -k < value.denominator:
        k -= 1
    return k


def v2(value):
    value = abs(value)
    if not value:
        raise ValueError("zero has no finite valuation")
    return (value & -value).bit_length() - 1


def logarithm_interval(value, terms=24):
    """ln(value), for 1<=value<=3, by a finite positive atanh series.

    Remainder <= 2*u^(2N+1)/((2N+1)*(1-u^2)), u=(value-1)/(value+1).
    """
    value = F(value)
    if value == 1:
        return F(0), F(0)
    assert 1 < value <= 3 and terms >= 1
    u = (value - 1) / (value + 1)
    lower = 2 * sum((u ** (2 * k + 1) / (2 * k + 1)
                     for k in range(terms)), F(0))
    error = 2 * u ** (2 * terms + 1) / ((2 * terms + 1) * (1 - u * u))
    return lower, lower + error


@lru_cache(maxsize=None)
def phase_interval(phase_power):
    if phase_power == 1:
        return F(0), F(0)
    if phase_power == 2:
        return F(1), F(1)
    low, high = logarithm_interval(phase_power)
    ln2low, ln2high = logarithm_interval(F(2))
    return low / ln2high, high / ln2low


def constants_and_endpoint_controls():
    check(rho(7) == F(28213, 2177280), "cutoff_constants")
    check(rho(8) == F(56021, 4976640), "cutoff_constants")
    check(rho(9) == F(111637, 11197440), "cutoff_constants")
    check(rho(7) - LAMBDA == F(509, 241920), "cutoff_sign_switch")
    check(rho(8) - LAMBDA == F(401, 995328) > 0, "cutoff_sign_switch")
    check(rho(9) - LAMBDA == -F(9899, 11197440) < 0, "cutoff_sign_switch")
    check(rho(7) - LAMBDA < F(1, 108), "length_one_beats_length_two")
    check(F(1, 18) - LAMBDA > 0, "length_one_beats_empty_block")
    check(rho(7) < F(1, 18), "phase_chord_slope_condition")
    for depth in range(7, 129):
        check(rho(depth + 1) < rho(depth), "rho_monotonicity_samples")
        check((rho(depth) > LAMBDA) == (depth in (7, 8)), "rho_sign_samples")
        check(rho(depth) < F(1, 18), "phase_endpoint_samples")
    for ell in range(2, 65):
        second = a_ell(ell + 2) - 2 * a_ell(ell + 1) + a_ell(ell)
        check(second == F(1, 6 * (1 << ell)) - F(8, 3 ** (ell + 3)) > 0,
              "convexity_formula_samples")
    cases = 0
    for depth in (7, 8, 9, 10, 12, 16, 32, 64, 128):
        coefficient = rho(depth) - LAMBDA
        for delta in sorted({depth + 1, max(depth + 1, 65), max(depth + 1, 128), 277}):
            for phase in (F(1, 2), F(16, 31), F(3, 4), F(1024, 1025), F(1)):
                left = phase / 9 + coefficient
                right = phase * a_ell(delta) + coefficient * delta
                envelope = max(left, right)
                for ell in range(delta + 1):
                    check(phase * a_ell(ell) + coefficient * ell <= envelope,
                          "general_max_envelope_samples")
                check(left > 0 and left > phase * a_ell(2) + 2 * coefficient,
                      "zero_and_two_dominated")
                if depth >= 9:
                    check(left > right, "negative_c_first_branch")
                cases += 1
    switches = []
    for depth, delta in ((7, 40), (8, 200)):
        coefficient = rho(depth) - LAMBDA
        tie = coefficient * (delta - 1) / (F(1, 9) - a_ell(delta))
        check(F(1, 2) < tie < 1, "phase_switch_inside_unit_strip")
        for phase, expected in (((tie + F(1, 2)) / 2, "delta"),
                                (tie, "tie"), ((tie + 1) / 2, "one")):
            first = phase / 9 + coefficient
            terminal = phase * a_ell(delta) + coefficient * delta
            actual = "one" if first > terminal else "delta" if terminal > first else "tie"
            check(actual == expected, "exact_phase_switch_branches")
        switches.append({"D": depth, "delta": delta, "exact_tie_f": str(tie)})
    check(F(1, 9) + rho(9) - LAMBDA
          > a_ell(65) + 65 * (rho(9) - LAMBDA),
          "false_universal_delta_endpoint_negative_control")
    check(a_ell(65) + 65 * (rho(7) - LAMBDA)
          > F(1, 9) + rho(7) - LAMBDA,
          "false_universal_length_one_negative_control")
    check(a_ell(277) + 277 * (rho(8) - LAMBDA)
          > F(1, 9) + rho(8) - LAMBDA,
          "depth_eight_late_delta_branch")
    DETAILS["endpoint_control"] = {"parameter_cases": cases, "exact_phase_switches": switches,
                                    "negative_controls": ["D9,delta65 disproves always using ell=delta",
                                                          "D7,delta65 disproves always using ell=1"]}


def phase_controls():
    for phase_power in (F(1), F(1025, 1024), F(9, 8), F(4, 3), F(3, 2), F(31, 16), F(2)):
        phase = 1 / phase_power
        theta_low, theta_high = phase_interval(phase_power)
        check(0 <= theta_low <= theta_high <= 1, "certified_phase_interval")
        check(theta_high <= 2 * (1 - phase), "convex_chord_phase_samples")
        for depth in (7, 8, 9, 16, 64, 128):
            check(rho(depth) * theta_high + phase / 9 <= F(1, 9),
                  "joint_phase_price_samples")
    ln3low, ln3high = logarithm_interval(F(3), 32)
    ln2low, ln2high = logarithm_interval(F(2), 32)
    check(F(84, 53) < ln3low / ln2high <= ln3high / ln2low < F(65, 41),
          "independent_certified_kappa_interval")
    check(3 ** 41 < 2 ** 65, "exact_kappa_upper_power")


def target_controls():
    slope = F(3, 4) * (LAMBDA + rho(9) * F(24, 41))
    boundary = F(1, 9) + rho(9) - LAMBDA
    check(slope == F(319261, 25505280), "D9_linear_upper_envelope")
    check(boundary == F(1234261, 11197440), "D9_linear_upper_envelope")
    gap_slope = F(34703, 1800000) - slope - F(2100, 311040)
    offset = F(12194703, 1800000) + boundary
    check(gap_slope == F(166643, 15940800000) > 0, "D9_conditional_gap")
    check(offset == F(48184418389, 6998400000), "D9_conditional_gap")
    check(658614 * gap_slope - offset == F(276487, 286934400000) > 0,
          "D9_conditional_threshold")
    check(658613 * gap_slope - offset == -F(2723087, 286934400000) < 0,
          "D9_conditional_threshold")
    check(F(100304, 48) == 2100 - F(31, 3) < 2100, "D9_conditional_count")
    check(17 * (2 * 3 ** 12 + 1) // 8 - 16 == 2258610 > 658614,
          "nonbase_size_comparison")
    check(4 + 2 ** 54 > 12, "nonbase_size_comparison")
    internal_count = sum(comb(9, ell) for ell in range(4))
    check(internal_count == 130 and 7 * internal_count == 910,
          "D9_vocabulary_envelope")
    for terminal_level in range(6):
        for barrier_increment in (1, 2):
            for crossing in range(1, 12):
                if terminal_level + barrier_increment - crossing >= 0:
                    check(crossing <= 7, "guarded_crossing_still_at_most_seven")
    DETAILS["D9_target"] = {"rho": str(rho(9)), "upper_slope": str(slope),
                             "boundary": str(boundary), "weight_coefficient": 2100,
                             "count_denominator": 48, "first_positive_m": 658614,
                             "gap_slope": str(gap_slope), "gap_offset": str(offset),
                             "internal_vocabulary": 130, "complete_guarded_vocabulary": 910,
                             "status": "Sufficient conditions only; neither actual-source budget is proved."}


def relative_profile(entry, phase_power, word):
    totals, barriers = [0], [entry]
    gammas = [(1 << entry) * phase_power]
    power = phase_power
    for value in word:
        assert value >= 1
        totals.append(totals[-1] + value)
        power *= 3
        barriers.append(entry + floor_log2_q(power))
        gammas.append(3 * gammas[-1] / (1 << value))
    return totals, barriers, gammas


def partition(totals, barriers, start, cut):
    result = []
    anchor = start
    while anchor <= cut:
        end = anchor + 1
        while end <= cut and totals[end] <= barriers[anchor]:
            end += 1
        last = end - 1
        result.append((anchor, end, last - anchor,
                       barriers[anchor] - totals[last],
                       barriers[last] - totals[last],
                       barriers[anchor] - totals[anchor]))
        anchor = end
    return result


def profile_control(totals, barriers, gammas, start, cut, depth, category):
    blocks = partition(totals, barriers, start, cut)
    _, stop, ell, undershoot, _, delta = blocks[0]
    check(delta > depth >= 7 and stop <= cut, category + "_hypotheses")
    check(all(totals[i] <= barriers[i] for i in range(start, cut + 1)), category + "_guards")
    increments = [F(1, 3) / gamma for gamma in gammas]
    phase = F(1 << delta) / gammas[start]
    first = sum(increments[start + 1:stop], F(0))
    first_bound = phase * a_ell(ell) / (1 << undershoot)
    check(first <= first_bound, category + "_first_entry_bound")
    check(first == sum(increments[start:stop], F(0)) - increments[start],
          category + "_initial_visit_canceled_once")
    weight = count = deep_drop = 0
    exact_after = price_after = F(0)
    for anchor, end, length, gap, level, entry in blocks[1:]:
        cost = sum(increments[anchor:end], F(0))
        price = LAMBDA * (length + 1)
        if length <= 3 and gap + length <= 4 and 0 <= level <= 5:
            if entry <= depth:
                weight += WEIGHTS[level]
                count += 1
                price += F(WEIGHTS[level], 311040)
            else:
                check(entry - level > 0, category + "_positive_deep_drop")
                deep_drop += entry - level
                price += rho(depth) * (entry - level)
        check(cost <= price, category + "_cutoff_block_prices")
        exact_after += cost
        price_after += price
    distance = cut - start
    variation = barriers[cut] - totals[start] - distance
    remaining = barriers[cut] - totals[stop] - (cut - stop)
    downward = sum(max(0, totals[i] - totals[i - 1] - barriers[i] + barriers[i - 1])
                   for i in range(stop + 1, cut + 1))
    check(deep_drop <= downward <= remaining <= variation - delta + ell,
          category + "_remaining_variation_credit")
    check(sum(end - anchor for anchor, end, *_ in blocks[1:]) == distance - ell,
          category + "_remaining_visit_count")
    after_bound = (LAMBDA * (distance - ell) + F(weight, 311040)
                   + rho(depth) * (variation - delta + ell))
    check(exact_after <= price_after <= after_bound, category + "_remaining_ledger")
    c = rho(depth) - LAMBDA
    first_branch = phase / 9 + c
    delta_branch = phase * a_ell(delta) + c * delta
    envelope = (LAMBDA * distance + rho(depth) * (variation - delta)
                + F(weight, 311040) + max(first_branch, delta_branch))
    exposed = sum(increments[start + 1:cut + 1], F(0))
    check(exposed == first + exact_after, category + "_original_carry_telescope")
    check(first_bound + after_bound <= envelope, category + "_joint_max_envelope")
    check(exposed <= envelope, category + "_new_whole_cut_ledger")
    if depth >= 9:
        check(first_branch > delta_branch, category + "_first_branch_selected")
        rational_phase_upper = ((LAMBDA + rho(depth) * F(24, 41)) * distance
                                + F(weight, 311040) + F(1, 9) + c)
        check(envelope <= rational_phase_upper, category + "_joint_phase_upper")
    return {"W_low": weight, "B_low": count, "V": variation,
            "initial_slack": delta, "first_stop": stop,
            "first_branch": first_branch, "delta_branch": delta_branch}


def formal_profile_controls():
    profile_count = cutoff_cuts = 0
    for delta in (65, 128):
        for phase_power in (F(1025, 1024), F(31, 16)):
            for ell in (0, 1, 2, delta // 2, delta):
                undershoot = delta if ell == 0 else 0
                internal = (() if ell == 0 else (delta - ell + 1,) + (1,) * (ell - 1))
                rise = floor_log2_q(phase_power * 3 ** (ell + 1))
                for overshoot in sorted({1, rise}):
                    word = list(internal) + [undershoot + overshoot]
                    stop = len(word)
                    total = sum(word)
                    for step in range(1, 25):
                        barrier = delta + floor_log2_q(phase_power * 3 ** (stop + step))
                        if profile_count % 3 == 0:
                            value = 1
                        else:
                            desired = 1 if profile_count % 3 == 1 else (0, 1, 4, 2)[step % 4]
                            next_slack = min(desired, barrier - total - 1)
                            value = barrier - total - next_slack
                        assert value >= 1
                        word.append(value)
                        total += value
                        assert total <= barrier
                    totals, barriers, gammas = relative_profile(delta, phase_power, word)
                    first = sum((F(1, 3) / gamma for gamma in gammas[1:stop]), F(0))
                    check(first == a_ell(ell) / (phase_power * (1 << undershoot)),
                          "sharp_formal_first_boundary_attainment")
                    for cut in (stop, stop + 1, stop + 24):
                        for depth in (7, 8, 9, 10, 16, 32, 64):
                            profile_control(totals, barriers, gammas, 0, cut, depth, "formal")
                            cutoff_cuts += 1
                    profile_count += 1
    DETAILS["formal_profiles"] = {"profiles": profile_count, "cutoff_cut_cases": cutoff_cuts,
                                   "cutoffs": [7, 8, 9, 10, 16, 32, 64],
                                   "initial_slacks": [65, 128],
                                   "scope": "Positive formal words, arbitrary original relative phase, no actual-source realization asserted."}


def actual_base_controls():
    L = 163
    target = (1 << L) - 1
    values, word, totals = [(3 ** (L + 2) + 13) // 128], [], [0]
    while values[-1] >= target:
        numerator = 3 * values[-1] + 1
        valuation = v2(numerator)
        values.append(numerator >> valuation)
        word.append(valuation)
        totals.append(totals[-1] + valuation)
    check(tuple(word[:16]) == P and len(word) == 216, "actual_base_guard_boundary")
    barriers = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7 for i in range(len(values))]
    gammas = [F(3 ** (L + i + 2), 1 << (L + 7 + totals[i])) for i in range(len(values))]
    cuts = (54, 55, 119, 160, 200, 207, 209, 212, 214, 215)
    final_D9 = None
    for cut in cuts:
        for depth in (7, 8, 9, 16, 32, 64):
            result = profile_control(totals, barriers, gammas, 16, cut, depth, "actual_base")
            if cut == 215 and depth == 9:
                final_D9 = result
    check(final_D9["W_low"] == 181340 and final_D9["V"] == 182,
          "actual_base_final_D9_weight")
    phase_power = gammas[16] / (1 << 65)
    theta_low, theta_high = phase_interval(phase_power)
    check(0 < theta_low <= theta_high < 1, "actual_base_original_phase_interval")
    check(rho(9) * theta_high + F(1, 9) / phase_power < F(1, 9),
          "actual_base_joint_phase_price")
    DETAILS["actual_base"] = {"r": 4, "L": L, "cuts": list(cuts),
                               "cutoff_cut_cases": len(cuts) * 6,
                               "full_declared_q": 263, "not_the_full_guarded_q": True,
                               "final_D9_W_low": final_D9["W_low"],
                               "final_D9_V": final_D9["V"],
                               "scope": "Only the base source was materialized; selected new-cutoff checks, no frozen-suite replay."}


def main():
    constants_and_endpoint_controls()
    phase_controls()
    target_controls()
    formal_profile_controls()
    actual_base_controls()
    inputs = [
        HERE / "CHECKER_SCOPE.md",
        HERE / "CUTOFF_ENVELOPE.md",
        HERE / "report_fragment.tex",
        HERE / "verify_general_cutoff.py",
        ROOT / "research_directions/source-bit-forcing-2026-12-08/dynamics/FIRST_BLOCK_VARIATION_CREDIT.md",
        ROOT / "research_directions/bounded-entry-carry-2026-12-08/arithmetic/WEIGHTED_DEEP_ENTRY_AND_BOUNDED_VOCABULARY.md",
        ROOT / "research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md",
    ]
    result = {
        "status": "passed", "date": "2026-12-08",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in inputs},
        "scope": [
            "Focused finite controls of the root's general-cutoff theorem; its complete ordinary proof remains separate.",
            "Both max-envelope branches and their exact phase-dependent tie are checked.",
            "Exact phase samples use rational logarithm intervals; no floating-point arithmetic.",
            "Original coefficient and incoming carry are retained, including single initial-visit cancellation.",
            "Only the base source is materialized; ten selected guarded cuts are not its full declared q.",
            "W<=2100m and 48B<=m remain unproved actual-source premises; the strict-loss transfer requires every inherited endpoint hypothesis.",
            "No frozen suite, historical suite, Lean replay, nonbase full source or external peer review."]}
    (HERE / "cutoff_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": result["assertions"],
                      "categories": result["categories"], "details": DETAILS}, indent=2))


if __name__ == "__main__":
    main()
