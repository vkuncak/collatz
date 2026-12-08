#!/usr/bin/env python3
"""Exact finite controls for the new first-block variation-credit proof.

Only r=4 is materialized. Formal profiles retain their original relative
coefficient throughout, and are never labelled prescribed-source orbits.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
LAMBDA = F(211, 19440)
RHO = F(28213, 2177280)
C = RHO - LAMBDA
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


@lru_cache(maxsize=None)
def a_ell(ell):
    return F(2, 3 * (1 << ell)) * (1 - F(2, 3) ** ell)


def floor_log2_q(value):
    k = value.numerator.bit_length() - value.denominator.bit_length()
    if k >= 0:
        if value.numerator < value.denominator << k:
            k -= 1
    elif value.numerator << -k < value.denominator:
        k -= 1
    return k


def v2(value):
    if value == 0:
        raise ValueError("v2 needs nonzero input")
    return (abs(value) & -abs(value)).bit_length() - 1


def relative_profile(entry, phase_power, word):
    """phase_power=1/f in [1,2); all subsequent coefficients are retained."""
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
    pieces = []
    anchor = start
    while anchor <= cut:
        end = anchor + 1
        while end <= cut and totals[end] <= barriers[anchor]:
            end += 1
        terminal = end - 1
        pieces.append((anchor, end, terminal - anchor,
                       barriers[anchor] - totals[terminal],
                       barriers[terminal] - totals[terminal],
                       barriers[anchor] - totals[anchor]))
        anchor = end
    return pieces


def credit_control(totals, barriers, gammas, start, cut, category):
    pieces = partition(totals, barriers, start, cut)
    anchor, stop, ell, undershoot, _, delta = pieces[0]
    check(delta >= 54 and stop <= cut, category + "_hypotheses")
    check(all(totals[i] <= barriers[i] for i in range(start, cut + 1)),
          category + "_guards")
    check(totals[stop] > barriers[start] and 0 <= ell <= delta,
          category + "_complete_first_stop")
    increments = [F(1, 3) / gamma for gamma in gammas]
    phase = F(1 << delta) / gammas[start]
    check(F(1, 2) < phase <= 1, category + "_original_phase")
    first = sum(increments[start + 1:stop], F(0))
    first_full = sum(increments[start:stop], F(0))
    check(first == first_full - increments[start], category + "_single_initial_cancellation")
    first_bound = phase * a_ell(ell) / (1 << undershoot)
    check(first <= first_bound, category + "_first_entry_budget")
    weight = low_count = deep_drop = 0
    after_price = F(0)
    for anchor, end, length, gap, level, entry in pieces[1:]:
        cost = sum(increments[anchor:end], F(0))
        charged = length <= 3 and gap + length <= 4 and 0 <= level <= 5
        price = LAMBDA * (length + 1)
        if charged and entry <= 7:
            weight += WEIGHTS[level]
            low_count += 1
            price += F(WEIGHTS[level], 311040)
        elif charged:
            check(entry > level, category + "_positive_deep_drop")
            deep_drop += entry - level
            price += RHO * (entry - level)
        check(cost <= price, category + "_inherited_block_prices")
        after_price += price
    d = cut - start
    total_variation_budget = barriers[cut] - totals[start] - d
    later_budget = barriers[cut] - totals[stop] - (cut - stop)
    later_downward = sum(max(0, totals[i] - totals[i - 1]
                                - barriers[i] + barriers[i - 1])
                         for i in range(stop + 1, cut + 1))
    check(deep_drop <= later_downward <= later_budget,
          category + "_later_disjoint_variation")
    check(later_budget <= total_variation_budget - delta + ell,
          category + "_first_crossing_credit")
    check(sum(end - anchor for anchor, end, *_ in pieces[1:]) == d - ell,
          category + "_remaining_visit_count")
    exposed = sum(increments[start + 1:cut + 1], F(0))
    coarse_after = (LAMBDA * (d - ell) + F(weight, 311040)
                    + RHO * later_budget)
    check(after_price <= coarse_after, category + "_summed_after_price")
    check(exposed <= first_bound + coarse_after, category + "_split_carry_ledger")
    upper = (LAMBDA * (d - delta) + RHO * total_variation_budget
             + F(weight, 311040) + phase * a_ell(delta))
    check(first_bound + coarse_after <= upper, category + "_endpoint_credit_ledger")
    check(exposed <= upper, category + "_new_whole_cut_ledger")
    old_upper = (LAMBDA * (d + 1) + RHO * total_variation_budget
                 + F(weight, 311040) - increments[start])
    phi = F(1, 1 << delta) - F(2, 3 ** (delta + 1))
    check(old_upper - upper == LAMBDA * (delta + 1) - phase * phi,
          category + "_exact_old_new_difference")
    check(upper < old_upper, category + "_strict_ledger_improvement")
    return {"first_stop": stop, "first_ell": ell, "W_low": weight,
            "B_low": low_count, "V": total_variation_budget,
            "exposed": exposed, "upper": upper}


def constants_controls():
    check(3 ** 53 > 2 ** 84, "exact_kappa_power_comparisons")
    check(3 ** 41 < 2 ** 65, "exact_kappa_power_comparisons")
    check(C == F(509, 241920) > 0, "credit_constants")
    check(53 * C - F(1, 9) == F(97, 241920) > 0, "endpoint_low_length_gaps")
    check(52 * C - F(5, 54) == F(113, 6720) > 0, "endpoint_low_length_gaps")
    check(F(31 * 163 - 1615, 53) == F(3438, 53) > 64, "retained_initial_depth")
    check(F(3, 4) - F(192, 697) == F(1323, 2788), "first_stop_before_q")
    check(F(1016, 41) - 1 == F(975, 41) > 1, "first_stop_before_q")
    check(F(31, 53) * F(8, 17) == F(248, 901), "initial_slack_affine_envelope")
    check(F(31, 53) * F(128, 17) - F(1615, 53) == -F(23487, 901),
          "initial_slack_affine_envelope")
    check(F(24, 41) * (F(8, 17) + F(3, 4)) == F(498, 697),
          "variation_affine_envelope")
    check(F(24, 41) * 8 - F(1208, 41) == -F(1016, 41),
          "variation_affine_envelope")
    slope = LAMBDA * (F(3, 4) - F(248, 901)) + RHO * F(498, 697)
    constant = LAMBDA * F(23487, 901) - RHO * F(1016, 41)
    check(slope == F(115910603, 8043090048), "new_upper_envelope")
    check(constant == -F(383724433, 10053862560), "new_upper_envelope")
    check(F(1, 3 * 2 ** 64) < F(1, 65536), "conservative_boundary_bound")
    gap_slope = F(34703, 1800000) - slope - F(1500, 311040)
    gap_constant = -F(12194703, 1800000) - constant - F(1, 65536)
    check(gap_slope == F(1148921069, 25134656400000) > 0,
          "conditional_contradiction_envelope")
    check(gap_constant == -F(86694001834810453, 12868944076800000),
          "conditional_contradiction_envelope")
    check(gap_slope * 147377 + gap_constant
          == F(162842828203, 12868944076800000) > 0,
          "conditional_contradiction_threshold")
    check(gap_slope * 147376 + gap_constant
          == -F(1134412691, 34317184204800) < 0,
          "conditional_contradiction_threshold")
    check(F(WEIGHTS[0], 67) == 1500 - F(196, 67) < 1500,
          "conditional_unweighted_target")
    allowance = (F(34703, 1800000) - slope) * 311040
    check(allowance == F(244723154638, 161616875) > 1514,
          "asymptotic_weight_allowance")
    L12 = 2 * 3 ** 12 + 1
    check(L12 == 1062883 and 17 * L12 // 8 - 16 == 2258610,
          "nonbase_size_comparison")
    check(4 + 2 ** 54 > 12 and 2258610 > 147377, "nonbase_size_comparison")
    DETAILS["constants"] = {"lambda": str(LAMBDA), "rho7": str(RHO), "c": str(C),
                            "conditional_weight_coefficient": 1500,
                            "conditional_count_denominator": 67,
                            "first_positive_integer_for_stated_envelope": 147377,
                            "asymptotic_weight_allowance": str(allowance)}


def endpoint_controls():
    check((a_ell(0), a_ell(1), a_ell(2)) == (F(0), F(1, 9), F(5, 54)),
          "initial_A_values")
    for ell in range(2, 257):
        second = a_ell(ell + 2) - 2 * a_ell(ell + 1) + a_ell(ell)
        check(second == F(1, 6 * (1 << ell)) - F(8, 3 ** (ell + 3)) > 0,
              "exact_A_convexity_samples")
    for delta in (54, 55, 65, 128, 256):
        for phase in (F(1, 2), F(2, 3), F(1024, 1025), F(1)):
            endpoint = phase * a_ell(delta) + C * delta
            for ell in range(delta + 1):
                check(phase * a_ell(ell) + C * ell <= endpoint,
                      "convex_endpoint_samples")
    phase = F(1024, 1025)
    check(phase * a_ell(1) + C > phase * a_ell(53) + 53 * C,
          "endpoint_below_cutoff_negative_control")
    check(phase * a_ell(1) > phase * a_ell(65),
          "contracted_boundary_is_not_first_carry_negative_control")
    entry_visit = phase * F(1, 3 * 2 ** 65)
    check(F(0) > -entry_visit, "double_initial_subtraction_negative_control")
    DETAILS["negative_controls"] = {
        "endpoint_delta53": "f=1024/1025, ell=1 beats ell=53; delta>=54 is retained.",
        "separate_first_carry": "At delta=65, ell=1, u=0, the sharp first carry f/9 exceeds f*A_65.",
        "initial_visit": "At ell=0 the first exposed contribution is zero, not a second negative initial visit."}


def formal_controls():
    profiles = cuts = 0
    first_lengths = set()
    for delta in (65, 128):
        for phase_power in (F(1), F(1025, 1024), F(3, 2), F(31, 16)):
            for ell in (0, 1, 2, 3, delta // 2, delta):
                undershoots = (delta,) if ell == 0 else sorted({0, delta - ell})
                for undershoot in undershoots:
                    internal = (() if ell == 0 else
                                (delta - undershoot - ell + 1,) + (1,) * (ell - 1))
                    total_rise = floor_log2_q(phase_power * 3 ** (ell + 1))
                    for overshoot in sorted({1, total_rise}):
                        word = list(internal) + [undershoot + overshoot]
                        tau = len(word)
                        total = sum(word)
                        previous_barrier = delta + total_rise
                        for step in range(1, 37):
                            barrier = delta + floor_log2_q(phase_power * 3 ** (tau + step))
                            if profiles % 3 == 0:
                                value = 1  # Long cheap/truncated pieces.
                            else:
                                desired = (1 if profiles % 3 == 1 else (0, 1, 4, 2)[step % 4])
                                next_slack = min(desired, barrier - total - 1)
                                value = barrier - total - next_slack
                            assert value >= 1
                            word.append(value)
                            total += value
                            assert total <= barrier
                            previous_barrier = barrier
                        totals, barriers, gammas = relative_profile(delta, phase_power, word)
                        phase = 1 / phase_power
                        exact_first = sum((F(1, 3) / g for g in gammas[1:tau]), F(0))
                        check(exact_first == phase * a_ell(ell) / (1 << undershoot),
                              "sharp_formal_first_block_attainment")
                        for cut in (tau, tau + 1, tau + 11, tau + 36):
                            credit_control(totals, barriers, gammas, 0, cut, "formal")
                            cuts += 1
                        first_lengths.add(ell)
                        profiles += 1
    DETAILS["formal_profiles"] = {"profiles": profiles, "guarded_cuts": cuts,
                                   "initial_slacks": [65, 128],
                                   "first_internal_lengths": sorted(first_lengths),
                                   "scope": "Arbitrary rational original phases; positive guarded formal words, not prescribed-source trajectories."}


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
    check(tuple(word[:16]) == P and len(word) == 216, "actual_base_guard_boundary")
    barriers = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7
                for i in range(len(states))]
    gammas = [F(3 ** (L + i + 2), 1 << (L + 7 + totals[i]))
              for i in range(len(states))]
    tau = next(i for i in range(17, len(states)) if totals[i] > barriers[16])
    check(tau == 54 and barriers[16] - totals[16] == 65, "actual_base_first_stop")
    for cut in range(tau, 216):
        final = credit_control(totals, barriers, gammas, 16, cut, "actual_base")
    check(final["W_low"] == 181340 and final["V"] == 182, "actual_base_final_ledger")
    DETAILS["actual_base"] = {"r": 4, "L": L, "first_stop": tau,
                               "guarded_cut_range": [tau, 215], "cut_count": 216 - tau,
                               "declared_q": 16 + 3 * (17 * L // 8 - 16) // 4,
                               "not_the_declared_full_cut": True,
                               "final_W_low": final["W_low"], "final_V": final["V"]}
    return states, word


def formal_source_budget_negative_control(base_states, actual_word):
    """Same base L/P/phase/full declared q, but deliberately nonactual valuations."""
    L = 163
    m = 17 * L // 8 - 16
    q = 16 + 3 * m // 4
    barriers = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7 for i in range(q + 1)]
    word, totals = list(P), [0]
    for value in word:
        totals.append(totals[-1] + value)
    delta = barriers[16] - totals[16]
    for value in (delta, 1):
        word.append(value)
        totals.append(totals[-1] + value)
    for i in range(19, q + 1):
        value = barriers[i] - 1 - totals[-1]
        assert value >= 1
        word.append(value)
        totals.append(totals[-1] + value)
    gammas = [F(3 ** (L + i + 2), 1 << (L + 7 + totals[i])) for i in range(q + 1)]
    record = credit_control(totals, barriers, gammas, 16, q, "formal_count_obstruction")
    check(record["W_low"] > 1500 * m, "formal_weight_target_negative_control")
    check(67 * record["B_low"] > m, "formal_count_target_negative_control")
    check(actual_word[16] != word[16] and v2(3 * base_states[16] + 1) != word[16],
          "formal_obstruction_not_actual_source")
    DETAILS["formal_source_budget_obstruction"] = {
        "L": L, "m": m, "q": q, "W_low": record["W_low"],
        "conditional_threshold": 1500 * m, "B_low": record["B_low"],
        "first_formal_valuation_after_P": word[16],
        "actual_base_valuation_at_same_index": actual_word[16],
        "scope": "Guards and the new ledger hold; this word fails the actual source valuation and asserts no future critical endpoint."}


def main():
    constants_controls()
    endpoint_controls()
    formal_controls()
    base_states, actual_word = actual_base_controls()
    formal_source_budget_negative_control(base_states, actual_word)
    dependencies = [
        HERE / "FIRST_BLOCK_VARIATION_CREDIT.md",
        HERE / "verify_first_block_credit.py",
        HERE / "report_fragment.tex",
        ROOT / "research_directions/bounded-entry-carry-2026-12-08/arithmetic/WEIGHTED_DEEP_ENTRY_AND_BOUNDED_VOCABULARY.md",
        ROOT / "research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md",
        ROOT / "research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md",
        ROOT / "research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md",
    ]
    receipt = {
        "status": "passed", "parent_research": "ce24e17e00c842717728ec060a246727d5655d84",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in dependencies},
        "scope": [
            "The uniform ledger is proved by the ordinary proof, not by finite sampling.",
            "Formal profiles retain original relative coefficients and are not actual source trajectories.",
            "Only r=4 is materialized, on 162 guarded cuts after the first stop; no full guarded q is claimed for it.",
            "W<=1500m and 67B<=m are unproved sufficient source conditions.",
            "The strict-loss contradiction retains the complete feasibility, critical total and no-suffix endpoint hypotheses.",
            "No historical suite, Lean replay, nonbase source trajectory or external peer review is claimed."]}
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": receipt["assertions"],
                      "categories": receipt["categories"], "details": DETAILS}, indent=2))


if __name__ == "__main__":
    main()
