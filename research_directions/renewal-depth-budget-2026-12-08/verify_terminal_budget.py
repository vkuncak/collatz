#!/usr/bin/env python3
"""Exact finite controls for the terminal-depth carry certificate.

Uniform conclusions use the written proof. Formal block controls do not
assert actualness; only the explicitly marked r=4 replay uses an orbit.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LAM = F(211, 19440)
DEN = 311040
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
COUNTS = Counter()


def check(condition, group):
    COUNTS[group] += 1
    assert condition, (group, COUNTS[group])


def psi(ell):
    return F(3, 2) ** ell - F(2, 3)


def phase(exponent):
    power = 3 ** exponent
    floor = power.bit_length() - 1
    return floor, F(2 ** floor, power)


def arithmetic_controls():
    mins = [(3 ** ell).bit_length() - 1 for ell in range(4)]
    check(mins == [0, 1, 3, 4], "exact_constants")
    maximizing_lengths = []
    for sigma in range(21):
        eligible = [
            (max(F(0), psi(ell) / max(2 ** sigma, 3 ** ell)
                 - LAM * (ell + 1)), ell)
            for ell in range(4) if sigma >= mins[ell]
        ]
        value, ell = max(eligible)
        expected = F(WEIGHTS[sigma], DEN) if sigma < 6 else F(0)
        check(value == expected, "exact_constants")
        if sigma < 6:
            maximizing_lengths.append(ell)
    check(maximizing_lengths == [0, 1, 1, 2, 2, 3], "exact_constants")
    check(max(psi(ell) / (ell + 1) for ell in range(4)) == F(65, 96),
          "exact_constants")
    check(LAM - F(65, 6144) == F(683, 2488320), "exact_constants")
    for ell in range(4):
        phi = F(1, 2 ** ell) - F(2, 3 ** (ell + 1))
        check(phi / 2 ** (5 - ell) < LAM * (ell + 1),
              "large_undershoot_boundary")
    # The proof of the long-block estimate is inherited, not re-proved by
    # these finite controls. The boundary and a modest range are checked.
    for ell in range(4, 41):
        phi = F(1, 2 ** ell) - F(2, 3 ** (ell + 1))
        check(phi <= LAM * (ell + 1), "long_block_boundary")

    slope = F(34703, 1800000) - LAM * F(3, 4) - (F(1, 3) - LAM) / 29
    constant = F(12194703, 1800000) + LAM
    check(slope == F(3353, 176175000), "thresholds")
    check(constant == F(329784481, 48600000), "thresholds")
    check(constant / slope == F(9563749949, 26824), "thresholds")
    check(slope * 356538 - constant == F(25363, 1409400000), "thresholds")
    check(slope * 356537 - constant < 0, "thresholds")
    # This last check concerns the conservative linear envelope; it does
    # not claim the exact floor-dependent threshold is optimal.
    weighted_slope = F(34703, 1800000) - F(2532 + 3400, DEN)
    check(weighted_slope * 32633 - constant > 0, "thresholds")
    check(weighted_slope * 32632 - constant < 0, "thresholds")
    check(2 * 3 ** 12 + 1 == 1062883, "thresholds")
    check((17 * (2 * 3 ** 12 + 1)) // 8 - 16 == 2258610, "thresholds")
    check(2258610 >= 356538, "thresholds")
    check(2652 * 24 - 3376 >= F(100304 * 24, 40), "thresholds")
    check(F(1, 3) - LAM == F(WEIGHTS[0], DEN), "thresholds")
    check(LAM * F(3, 4) == F(2532, DEN), "thresholds")


def formal_block_controls():
    cases = 0
    for exponent in range(6, 26):
        last_floor, last_phase = phase(exponent)
        for ell in range(4):
            first_floor, first_phase = phase(exponent - ell)
            barrier_difference = last_floor - first_floor
            for sigma in range(barrier_difference, 11):
                undershoot = sigma - barrier_difference
                for values in product(range(1, 4), repeat=ell):
                    delta = undershoot + sum(values)
                    gamma = F(2 ** delta, 1) / first_phase
                    carry = F(1, 3) / gamma
                    for value in values:
                        gamma *= F(3, 2 ** value)
                        carry += F(1, 3) / gamma
                    cases += 1
                    check(gamma == F(2 ** sigma, 1) / last_phase,
                          "formal_original_entries")
                    check(carry <= psi(ell) / gamma,
                          "formal_terminal_bound")
                    check(carry <= psi(ell) / max(2 ** sigma, 3 ** ell),
                          "formal_phase_bound")
                    expensive_set = undershoot + ell <= 4
                    charge = F(WEIGHTS[sigma], DEN) if expensive_set and sigma <= 5 else F(0)
                    check(carry <= LAM * (ell + 1) + charge,
                          "formal_weighted_block")
    return cases


def base_source_controls():
    r = 4
    L = 2 * 3 ** r + 1
    target = 2 ** L - 1
    z = (3 ** (L + 2) + 13) // 128
    p = 16
    expected = [4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1]
    values, states, totals = [], [z], [0]
    while states[-1] >= target:
        numerator = 3 * states[-1] + 1
        value = (numerator & -numerator).bit_length() - 1
        values.append(value)
        totals.append(totals[-1] + value)
        states.append(numerator >> value)
        assert len(values) < 1000
    check(values[:p] == expected, "actual_base_source")
    check(len(values) == 216, "actual_base_source")
    check(all(y >= target for y in states[:-1]), "actual_base_source")
    check(states[-1] < target, "actual_base_source")
    barriers = [phase(L + i + 2)[0] - L - 7 for i in range(len(states))]
    gammas = [F(3 ** (L + i + 2), 2 ** (L + 7 + totals[i]))
              for i in range(len(states))]
    check(all(totals[i] <= barriers[i] for i in range(216)), "actual_base_source")
    increments = [F(1, 3) / g for g in gammas]
    seen_blocks = set()
    final_record = None
    for cut in range(p, 216):
        anchor, weight, blocks = p, 0, []
        bstar = 0
        while anchor <= cut:
            end = anchor + 1
            while end <= cut and totals[end] <= barriers[anchor]:
                end += 1
            last = end - 1
            ell = last - anchor
            undershoot = barriers[anchor] - totals[last]
            sigma = barriers[last] - totals[last]
            in_expensive_set = ell <= 3 and undershoot + ell <= 4
            bstar += int(in_expensive_set)
            charge = WEIGHTS[sigma] if in_expensive_set and sigma <= 5 else 0
            weight += charge
            blocks.append((anchor, end, ell, undershoot, sigma))
            if (anchor, end) not in seen_blocks:
                seen_blocks.add((anchor, end))
                carry = sum(increments[anchor:end], F(0))
                check(carry <= LAM * (ell + 1) + F(charge, DEN),
                      "actual_base_unique_blocks")
                check(carry <= psi(ell) / gammas[last],
                      "actual_base_terminal_bound")
            anchor = end
        actual = sum(increments[p + 1:cut + 1], F(0))
        visits = cut - p + 1
        upper = F(3376 * visits + weight, DEN) - increments[p]
        check(actual <= upper, "actual_base_whole_prefix")
        check(weight <= WEIGHTS[0] * bstar, "actual_base_charge_comparison")
        if cut == 215:
            final_record = {
                "guarded_cut": cut, "B_star": bstar, "weighted_charge": weight,
                "renewal_blocks": len(blocks),
                "actual_delta_e": {"numerator": actual.numerator, "denominator": actual.denominator},
                "upper_bound": {"numerator": upper.numerator, "denominator": upper.denominator},
            }
    return {"r": r, "L": L, "first_odd_checkpoint_below_original_target": 216,
            "guarded_prefixes_checked": 200, "unique_blocks_checked": len(seen_blocks),
            "last_prefix": final_record}


def main():
    arithmetic_controls()
    formal_cases = formal_block_controls()
    base = base_source_controls()
    dependencies = [
        "research_directions/post-stopping-carry-2026-12-08/POST_STOPPING_SYNTHESIS.md",
        "research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md",
    ]
    bound_files = [HERE / "TERMINAL_DEPTH_BUDGET.md", Path(__file__).resolve()]
    hashes = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
              for path in bound_files + [ROOT / p for p in dependencies]}
    record = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "baseline_main": "47174a6d1089bac15c7f910cd7122cc40e57f62e",
        "assertions_by_group": dict(COUNTS), "total_exact_assertions": sum(COUNTS.values()),
        "formal_block_cases": formal_cases, "base_control": base,
        "sha256": hashes,
        "scope": {
            "uniform_claims_have_written_proofs": True,
            "source_weighted_count_proved": False,
            "source_B_star_count_proved": False,
            "uniform_m_over_60_proved": False,
            "uniform_central_band_exclusion_proved": False,
            "collatz_conjecture_proved": False,
            "formal_controls_claimed_actual": False,
            "nonbase_source_materialized": False,
            "historical_suites_replayed": False,
            "new_lean_replay": False,
            "new_deep_external_input": False,
        },
    }
    (HERE / "validation.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"status": record["status"], "total_exact_assertions": record["total_exact_assertions"],
                      "formal_block_cases": formal_cases, "base_unique_blocks": base["unique_blocks_checked"]}, indent=2))


if __name__ == "__main__":
    main()
