#!/usr/bin/env python3
"""Exact controls for original-scale renewal carry budgets.

Positive-word controls are formal. This suite does not materialize a
nonbase source, replay the separately owned base certificate, or prove
the missing source bound on short renewal blocks.
"""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import random

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
DETAILS = {}
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
LAMBDA = F(211, 19440)


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def compositions(total, length):
    if length == 0:
        if total == 0:
            yield ()
        return
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - length + 2):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail


def phi(ell):
    return F(1, 2 ** ell) - F(2, 3 ** (ell + 1))


def floor_log2(value):
    numerator, denominator = value.numerator, value.denominator
    result = numerator.bit_length() - denominator.bit_length()
    if result >= 0:
        if numerator < denominator << result:
            result -= 1
    elif numerator << -result < denominator:
        result -= 1
    return result


def block_bound(phase, delta, ell, undershoot):
    return phase / 3 * (
        F(1, 2 ** delta)
        + F(2) ** (1 - undershoot - ell) * (1 - F(2, 3) ** ell)
    )


def exhaustive_blocks():
    words = 0
    for delta in range(11):
        for ell in range(delta + 1):
            totals = (0,) if ell == 0 else range(ell, delta + 1)
            for total in totals:
                undershoot = delta - total
                for word in compositions(total, ell):
                    words += 1
                    for phase in (F(3, 5), F(7, 8)):
                        gamma = F(2 ** delta, 1) / phase
                        cumulative = 0
                        cost = 1 / (3 * gamma)
                        for k, valuation in enumerate(word, 1):
                            cumulative += valuation
                            cost += F(2 ** cumulative, 3 ** k) / (3 * gamma)
                            check(cumulative <= delta - undershoot - ell + k,
                                  "backward_positive_budget")
                        upper = block_bound(phase, delta, ell, undershoot)
                        relaxed = phase * F(1, 2 ** undershoot) * phi(ell)
                        check(cost <= upper <= relaxed <= phase / 3 < F(1, 3),
                              "sharp_block_upper")
                        extremizer = (() if ell == 0 else
                                      (total - ell + 1,) + (1,) * (ell - 1))
                        if word == extremizer:
                            check(cost == upper, "attained_block_maximum")
                        if delta == undershoot + ell:
                            check(upper == relaxed, "relaxed_block_equality")
                        t = ell + 1
                        barrier_growth = floor_log2(F(3 ** t, 1) / phase)
                        for overshoot in sorted({1, 2, barrier_growth, barrier_growth + 1}):
                            crossing_valuation = undershoot + overshoot
                            new_total = cumulative + crossing_valuation
                            entry = gamma * F(3 ** t, 2 ** new_total)
                            expected = F(3 ** t, 2 ** overshoot) / phase
                            check(new_total == delta + overshoot and entry == expected,
                                  "original_entry_overshoot")
                            check(floor_log2(entry) == barrier_growth - overshoot,
                                  "entry_slack_identity")
                            check((entry > 1) == (overshoot <= barrier_growth),
                                  "renewal_anchor_guard")
                            check(1 / (3 * entry)
                                  == phase * F(2 ** overshoot, 3 ** (t + 1)),
                                  "entry_carry_index")
    DETAILS["exhaustive_positive_blocks"] = words
    DETAILS["block_scope"] = "Formal positive words at two exact rational phases."


def charge_constants():
    check(phi(0) == F(1, 3), "renewal_constants")
    check(phi(1) == F(5, 18), "renewal_constants")
    check(phi(2) == F(19, 108), "renewal_constants")
    check(phi(4) / 5 == LAMBDA, "renewal_constants")
    check(F(1, 96) < LAMBDA < F(1, 3), "renewal_constants")
    for ell in range(101):
        check(0 < phi(ell + 1) < phi(ell), "phi_monotonicity")
        check(phi(ell + 1) / (ell + 2) < phi(ell) / (ell + 1),
              "per_visit_monotonicity")
        for undershoot in range(13):
            t = ell + 1
            relaxed = F(1, 2 ** undershoot) * phi(ell)
            b4 = int(t <= 4)
            bstar = int(ell <= 3 and undershoot + ell <= 4)
            check(relaxed <= LAMBDA * t + (F(1, 3) - LAMBDA) * b4,
                  "short_block_charging")
            check(relaxed <= LAMBDA * t + (F(1, 3) - LAMBDA) * bstar,
                  "undershoot_charging")
            check(relaxed == F(2) ** (-undershoot - ell)
                  * (1 - F(2, 3) ** t), "undershoot_charge_identity")
    for m in range(24, 3001):
        substituted = LAMBDA * (F(3 * m, 4) + 1) + (F(1, 3) - LAMBDA) * F(m, 40)
        expected = F(m, 60) - F(361 * m - 8440, 777600)
        check(substituted == expected < F(m, 60), "short_block_threshold")
        if m >= 2593:
            check(F(34703 * m - 12194703, 1800000) > F(m, 60),
                  "loss_contradiction_threshold")
    check(361 * 23 < 8440 < 361 * 24, "renewal_constants")
    check(4703 * 2593 - 12194703 == 176, "renewal_constants")


def partition(totals, barriers, start, cut):
    blocks = []
    anchor = start
    while anchor <= cut:
        if totals[anchor] > barriers[anchor]:
            return blocks, anchor
        end = anchor + 1
        while end <= cut and totals[end] <= barriers[anchor]:
            end += 1
        blocks.append((anchor, end))
        anchor = end
    return blocks, None


def formal_profile(L, mode, seed):
    n, p = 17 * L // 8, 16
    m, d = n - p, 3 * (n - p) // 4
    q = p + d
    powers = [3 ** (L + 2 + i) for i in range(n + 2)]
    barriers = [x.bit_length() - 1 - L - 7 for x in powers]
    phases = [F(1 << (x.bit_length() - 1), x) for x in powers]
    totals = [0]
    for valuation in P:
        totals.append(totals[-1] + valuation)
    rng = random.Random(100000 * L + 100 * mode + seed)
    for i in range(p + 1, n + 1):
        if mode == 0:
            new = barriers[i]
        elif mode == 1:
            new = barriers[i] - 1
        elif mode == 2:
            new = min(totals[-1] + 3, barriers[i] - 1)
        elif mode == 3:
            new = totals[-1] + 1
        elif mode == 4:
            new = totals[-1] + rng.randint(1, barriers[i] - totals[-1])
        else:
            new = totals[-1] + min(rng.randint(1, 6), barriers[i] - totals[-1])
        totals.append(new)
    check(all(0 < totals[i] - totals[i - 1] for i in range(1, n + 1)),
          "formal_positive_valuations")
    check(all(totals[i] <= barriers[i] for i in range(n + 1)),
          "formal_original_barriers")

    cofactors = [13]
    for total in totals:
        cofactors.append(3 * cofactors[-1] + (1 << (total + 7)))
    carries = [F((1 << L) * cofactors[i], powers[i]) for i in range(n + 2)]
    inverse = [F(1 << (L + 7 + totals[i]), powers[i]) for i in range(n + 1)]
    for i in range(n + 1):
        check(carries[i + 1] - carries[i] == inverse[i] / 3,
              "independent_cofactor_carry")

    blocks, failure = partition(totals, barriers, p, q)
    check(failure is None and sum(b - a for a, b in blocks) == d + 1,
          "whole_cut_partition")
    exact_total = F(0)
    q_total = F(0)
    relaxed_total = F(0)
    b4 = bstar = 0
    for a, b in blocks:
        ell = b - a - 1
        delta = barriers[a] - totals[a]
        undershoot = barriers[a] - totals[b - 1]
        exact = carries[b] - carries[a]
        check(delta >= undershoot + ell >= 0, "block_data_feasibility")
        check(all(totals[i] <= barriers[a] <= barriers[i] for i in range(a, b)),
              "automatic_interior_guards")
        upper = block_bound(phases[a], delta, ell, undershoot)
        relaxed = phases[a] * F(1, 2 ** undershoot) * phi(ell)
        check(exact <= upper <= relaxed, "whole_word_block_bound")
        if b <= q:
            overshoot = totals[b] - barriers[a]
            entry = 1 / inverse[b]
            check(entry == F(3 ** (b - a), 2 ** overshoot) / phases[a],
                  "whole_word_original_entry")
            check(barriers[b] - totals[b]
                  == barriers[b] - barriers[a] - overshoot,
                  "whole_word_entry_slack")
        if mode in (0, 1) and a >= p + 1:
            check(exact == upper == relaxed, "formal_constant_slack_sharpness")
        exact_total += exact
        q_total += upper
        relaxed_total += relaxed
        b4 += int(b - a <= 4)
        bstar += int(ell <= 3 and undershoot + ell <= 4)

    desired = carries[q + 1] - carries[p + 1]
    initial = inverse[p] / 3
    check(desired == exact_total - initial, "initial_anchor_subtraction")
    check(desired <= q_total - initial <= relaxed_total - initial < F(len(blocks), 3),
          "full_weighted_ledger")
    bound4 = LAMBDA * (d + 1) + (F(1, 3) - LAMBDA) * b4 - initial
    boundstar = LAMBDA * (d + 1) + (F(1, 3) - LAMBDA) * bstar - initial
    check(desired <= boundstar <= bound4, "full_short_block_certificate")
    if 40 * b4 <= m:
        check(desired < F(m, 60), "passing_short_block_certificate")
    if 40 * bstar <= m:
        check(desired < F(m, 60), "passing_undershoot_certificate")

    tau = blocks[0][1]
    check(tau < q and totals[tau] > barriers[p], "first_stop_before_cut")
    post = carries[q + 1] - carries[tau]
    post_q = sum((block_bound(phases[a], barriers[a] - totals[a], b - a - 1,
                             barriers[a] - totals[b - 1])
                  for a, b in blocks[1:]), F(0))
    check(post <= post_q and desired == carries[tau] - carries[p + 1] + post,
          "post_stop_ledger_indexing")

    # Exact rational lower comparisons make the logarithmic Yu right side
    # larger still. This tests numerical redundancy, not Yu's theorem.
    C = 2 * 10 ** 16
    for i in range(tau, n):
        check(totals[i] + 3 > F(L, 2) + 22, "post_stop_elapsed_lower")
        check(totals[i + 1] + 7 <= 4 * L + 3
              < C * (totals[i] + 3) * 5, "scalar_yu_redundancy")
    # The known terminal oddness symbol at clock 1+S_n may be included.
    max_run_left = totals[n] + 8
    earliest_run_right_lower = C * (totals[tau] + 2) * 5
    check(max_run_left < earliest_run_right_lower,
          "post_stop_run_redundancy")

    if mode == 1:
        tail_blocks, tail_failure = partition(totals, barriers, p + 1, q)
        check(tail_failure is None and len(tail_blocks) >= (d + 1) // 2,
              "formal_linear_renewal_count")
        check(desired == sum(phases[p + 1:q + 1], F(0)) / 6,
              "formal_constant_slack_mass")
        check(desired >= (F(7159, 10000) * d - F(3, 5)) / 6,
              "formal_phase_lower_control")

    # Force a first barrier failure in an otherwise guarded ones path.
    # The renewal guard screen must expose it as an anchor, not skip it.
    for failed_index in (p + 1, p + 2, q - 1, q):
        probe = totals[:p + 1] + [totals[p] + i - p for i in range(p + 1, q + 1)]
        probe[failed_index] = barriers[failed_index] + 1
        _, detected = partition(probe, barriers, p, failed_index)
        check(detected == failed_index, "anchor_detects_first_failure")

    return {"L": L, "mode": mode, "seed": seed, "blocks": len(blocks),
            "short_blocks": b4, "costly_blocks": bstar,
            "short_certificate_passes": 40 * b4 <= m,
            "scope": "Formal source-affine profile; actualness not asserted."}


def redundancy_constants():
    for L in range(163, 513):
        n = 17 * L // 8
        up = (3 ** (L + 18)).bit_length() - 1 - L - 7
        un = (3 ** (L + n + 2)).bit_length() - 1 - L - 7
        check(up > F(L, 2) + 19, "exact_initial_barrier_lower")
        check(un < 4 * L - F(19, 5) and un <= 4 * L - 4,
              "exact_horizon_barrier_upper")
        check(4 * L + 4 < 5 * 10 ** 16 * L,
              "exact_yu_redundancy_margin")
    check(3 ** 2 > 2 ** 3 and 3 ** 5 < 2 ** 8,
          "exact_rotation_brackets")


def main():
    exhaustive_blocks()
    charge_constants()
    redundancy_constants()
    DETAILS["formal_profiles"] = [formal_profile(L, mode, seed)
                                  for L in (163, 256, 501)
                                  for mode in range(6)
                                  for seed in ((0, 1) if mode >= 4 else (0,))]
    dependencies = [HERE / "ORIGINAL_SCALE_RENEWAL_BUDGETS.md", Path(__file__).resolve()]
    fragment = HERE / "report_fragment.tex"
    if fragment.exists():
        dependencies.append(fragment)
    dependencies += [ROOT / name for name in (
        "research_directions/source-occupation-2026-12-08/occupation/CARRY_TELESCOPING_AND_OBSTRUCTIONS.md",
        "research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md",
        "research_directions/source-carry-upper-bound-2026-12-08/precision/PRECISION_STOPPED_CARRY.md",
        "research_directions/source-occupation-2026-12-08/source/SOURCE_TIME_AND_SHALLOW_ENTRY.md",
        "research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md",
    )]
    receipt = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "baseline": "4a8096f4d986e6d04879616b3adec24a1005d384",
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in dependencies},
        "limitations": [
            "Formal blocks and profiles are not certified source trajectories.",
            "The separate precision component owns the actual base stopping replay.",
            "No nonbase full source, source renewal-count theorem, or uniform m/60 bound is computed.",
            "No imported Yu/Rhin theorem, Lean proof, or historical suite is replayed.",
        ],
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "assertions": receipt["assertions"],
                      "categories": receipt["categories"]}, sort_keys=True))


if __name__ == "__main__":
    main()
