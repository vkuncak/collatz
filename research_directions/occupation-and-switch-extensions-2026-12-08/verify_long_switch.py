#!/usr/bin/env python3
"""Exact finite controls for LONG_SWITCH_EXCLUSION.md.

No historical files or receipts are rewritten. The uniform conclusions
rest on the accompanying proofs, not on extrapolation from these checks.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "source-contract-tests-2026-12-08"
PREFIX = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
ALPHA = F(7159, 10000)
BETA = F(36341, 50000)
CHECKS: Counter[str] = Counter()


def check(condition: bool, label: str) -> None:
    if not condition:
        raise AssertionError(label)
    CHECKS[label] += 1


def v2(value: int) -> int:
    value = abs(value)
    if not value:
        raise ValueError("zero has no finite valuation")
    return (value & -value).bit_length() - 1


def cumulative(word: tuple[int, ...]) -> list[int]:
    result = [0]
    for exponent in word:
        if exponent < 1:
            raise ValueError("positive valuation required")
        result.append(result[-1] + exponent)
    return result


def numerator(word: tuple[int, ...]) -> int:
    total, result = 0, 0
    for exponent in word:
        result = 3 * result + (1 << total)
        total += exponent
    return result


def numerator_from_sums(sums: list[int]) -> int:
    n = len(sums) - 1
    return sum(3 ** (n - 1 - i) * (1 << sums[i]) for i in range(n))


def word_from_sums(sums: list[int]) -> tuple[int, ...]:
    return tuple(right - left for left, right in zip(sums, sums[1:]))


def pair_word(pattern: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a for bit in pattern for a in ((1, 2) if bit == 0 else (2, 1)))


def compositions(total: int, parts: int):
    if parts == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def qstar(m: int) -> int:
    return (36341 * (m - 1) + 1545000 + 108476) // 108477


def record_fraction(value: F) -> dict[str, str]:
    scale = 10**12
    lower = value.numerator * scale // value.denominator
    return {
        "numerator": str(value.numerator), "denominator": str(value.denominator),
        "floor_scaled_1e12": str(lower), "strict_upper_scaled_1e12": str(lower + 1),
    }


def exhaustive_extrema() -> dict:
    counts = Counter()
    for base_exponent in (5, 12):
        base_floor = (3**base_exponent).bit_length() - 1
        for initial_slack in (1, 3):
            shift = base_floor - initial_slack
            for n in range(3, 9):
                caps = [(3 ** (base_exponent + i)).bit_length() - 1 - shift
                        for i in range(n + 1)]
                s = caps[-1]
                lam = F(3**n, 1 << s)
                gamma = F(3 ** (base_exponent + n), 1 << (shift + s))
                unrestricted = F(
                    3 ** (n - 1) + sum(3 ** (n - 1 - i) * (1 << caps[i])
                                      for i in range(1, n)), 1 << s)
                for q in range(1, (n - 1) // 2 + 1):
                    d, ell = 2 * q, n - 2 * q
                    rho = F(8, 9)**q
                    tail = sum((F(3 ** (n - 1 - i) * (1 << caps[i]), 1 << s)
                                for i in range(d + 1, n)), F())
                    cap = 7 * lam - F(20, 3) * lam * rho + tail
                    prefix_upper = sum(
                        (F(3 ** (n - 1 - i) * (1 << caps[i]), 1 << s)
                         for i in range(1, d + 1)), F())
                    check(unrestricted - cap == prefix_upper - F(20, 3) * lam * (1 - rho),
                          "exact_maximum_loss_identity")
                    all_values = []
                    for pattern in product((0, 1), repeat=q):
                        slots = pair_word(pattern)
                        values = []
                        for rest in compositions(s - 3 * q, ell):
                            word = slots + rest
                            sums = cumulative(word)
                            counts["compositions_enumerated"] += 1
                            if all(sums[i] <= caps[i] for i in range(n + 1)):
                                value = numerator(word)
                                check(value == numerator_from_sums(sums), "two_ordered_numerator_formulas")
                                values.append(value)
                        check(bool(values), "all_pattern_completion_classes_nonempty")
                        all_values.extend(values)
                        high = cumulative(slots) + caps[d + 1:]
                        low = cumulative(slots) + [3 * q + i for i in range(1, ell)] + [s]
                        expected_high = numerator_from_sums(high)
                        expected_low = numerator_from_sums(low)
                        check(max(values) == expected_high, "enumerated_fixed_pattern_maximum")
                        check(min(values) == expected_low, "enumerated_fixed_pattern_minimum")
                        correction = F(2, 9) * lam * sum(
                            ((1 - bit) * F(8, 9)**i for i, bit in enumerate(pattern)), F())
                        check(F(expected_high, 1 << s) == cap - correction, "exact_fixed_pattern_correction")
                        check(0 <= correction <= 2 * lam * (1 - rho), "pattern_diameter_bound")
                        # Independently visit every point on the stated monotone path.
                        moving = high.copy()
                        previous = expected_high
                        for i in range(d + 1, n):
                            while moving[i] > low[i]:
                                old_sum = moving[i]
                                moving[i] -= 1
                                current = numerator_from_sums(moving)
                                step = 3 ** (n - 1 - i) * (1 << (old_sum - 1))
                                check(previous - current == step, "coordinate_path_step")
                                check(F(step, 1 << s) < gamma / 6, "strict_interpolation_gap")
                                check(all(b > a for a, b in zip(moving, moving[1:])), "coordinate_path_positivity")
                                check(all(moving[j] <= caps[j] for j in range(n + 1)), "coordinate_path_barriers")
                                previous = current
                                counts["coordinate_steps"] += 1
                        check(moving == low and previous == expected_low, "coordinate_path_reaches_minimum")
                        counts["pattern_classes"] += 1
                        counts["feasible_compositions"] += len(values)
                    check(F(max(all_values), 1 << s) == cap, "enumerated_global_sharp_maximum")
                    counts["slot_families"] += 1
    return {"base_exponents": [5, 12], "initial_slacks": [1, 3],
            "length_range": [3, 8], "counts": dict(counts)}


def constants_and_cut() -> dict:
    old = json.loads((PREVIOUS / "rotation_receipt.json").read_text())
    check(old["constants"]["alpha"] == "7159/10000", "frozen_alpha_retained")
    check(old["constants"]["beta"] == "36341/50000", "frozen_beta_retained")
    check(old["constants"]["phase_error"] == "3/5", "frozen_rotation_error_retained")
    check(ALPHA + 2 * BETA == F(108477, 50000), "combined_rotation_slope")
    check(F(2, 3) * F(309, 10) - F(3, 5) == 20, "strict_exclusion_margin")
    check(BETA / (ALPHA + 2 * BETA) == F(36341, 108477), "slot_threshold_slope")
    check(3**181 > 56 * 2**221, "certified_coefficient_exceeds_56")
    a, b = F(36341, 108477), F(1508659, 108477)
    cut_threshold = (2 * b + F(11, 4)) / (F(3, 4) - 2 * a)
    check(cut_threshold == F(13262519, 34703) < 383, "all_length_cut_threshold")
    check(a * 330 + b + 1 < F(329, 2), "slot_domain_at_minimum_m")
    check(a < F(1, 2), "slot_domain_monotone_margin")
    check((17 * (2 * 3**6 + 1)) // 8 - 16 == 3084, "nonbase_progression_length_bound")
    sampled = [330, 365, 366, 382, *range(383, 401), 3084, 10**6, 2**100]
    rows = []
    for m in sampled:
        q = qstar(m)
        value = (ALPHA + 2 * BETA) * q - BETA * (m - 1)
        check(value >= F(309, 10), "integer_threshold_sufficient")
        check((ALPHA + 2 * BETA) * (q - 1) - BETA * (m - 1) < F(309, 10),
              "integer_threshold_is_minimal_for_bound")
        check(q <= (m - 1) // 2, "slot_domain_control")
        if m >= 383:
            check(2 * q <= 3 * m // 4, "predeclared_cut_control")
        rows.append({"m": str(m), "qstar": str(q), "cut_positions": str(3 * m // 4)})
    return {"alpha": str(ALPHA), "beta": str(BETA), "threshold_slope": str(a),
            "threshold_intercept": str(b), "cut_sufficient_m": 383,
            "cut_affine_threshold": str(cut_threshold), "integer_controls": rows}


def residual_r4() -> dict:
    r, L, p, t = 4, 163, len(PREFIX), sum(PREFIX)
    n, T0 = 17 * L // 8, L + 7
    m = n - p
    caps = [(3 ** (L + i + 2)).bit_length() - 1 - T0 for i in range(n + 1)]
    s, u = caps[n], caps[n] - t
    target = (1 << L) - 1
    source = (3 ** (L + 2) + 13) // 128
    x = (3**p * source + numerator(PREFIX)) // (1 << t)
    lam, gamma = F(3**m, 1 << u), F(3 ** (L + n + 2), 1 << (T0 + s))
    A = F(3 ** (m - 1) +
          sum(3 ** (m - 1 - i) * (1 << (caps[p + i] - t)) for i in range(1, m)),
          1 << u)
    a, c = 1 + lam, F(62, 3) * gamma
    W = A - c - a
    lower, upper = a + W / 3, a + 2 * W / 3
    Y = (lam * x + lower).__ceil__()
    while Y % 2 == 0 or Y % 3 == 0:
        Y += 1
    yoff = Y - lam * x
    check(W > 0 and lower <= yoff <= upper, "r4_first_eligible_band_endpoint")
    check(Y >= target and 0 <= yoff - lower < 4, "r4_original_target_and_odd_spacing")
    check(qstar(m) == 125, "r4_explicit_threshold")
    check(2 * 123 <= 3 * m // 4 < 2 * qstar(m), "r4_cut_boundary_distinction")

    def maximum_profile(q):
        pairs = (2, 1) * q
        sums = cumulative(PREFIX + pairs) + caps[p + 2 * q + 1:]
        value = F(numerator_from_sums(sums), 1 << s) - F(3**(n - p) * numerator(PREFIX), 1 << s)
        rho = F(8, 9)**q
        formula = 7 * lam - F(20, 3) * lam * rho + sum(
            (F(3 ** (n - 1 - i) * (1 << caps[i]), 1 << s)
             for i in range(p + 2 * q + 1, n)), F())
        check(value == formula, "r4_direct_maximum_formula")
        return sums, value

    rows = []
    for q in (120, 123, 124, 125):
        _, cap = maximum_profile(q)
        rows.append({"q": q, "maximum_offset": record_fraction(cap),
                     "margin_above_real_band_bottom": record_fraction(cap - lower),
                     "margin_above_first_eligible_endpoint": record_fraction(cap - yoff)})
        if q == 120:
            check(cap > yoff, "r4_below_threshold_bracketing")
        if q == 123:
            check(lower < cap < yoff, "r4_discrete_candidate_exclusion_before_real_exclusion")
        if q >= 124:
            check(cap < lower, "r4_above_threshold_real_band_exclusion")

    # One new below-threshold near-completion, using all (2,1) slots.
    q = 120
    moving, _ = maximum_profile(q)
    d = p + 2 * q
    required = (1 << s) * Y - 3**n * source
    current = numerator_from_sums(moving)
    steps = 0
    stopped = False
    for i in range(d + 1, n):
        floor = t + 3 * q + i - d
        while moving[i] > floor:
            step = 3 ** (n - 1 - i) * (1 << (moving[i] - 1))
            if current - step < required:
                stopped = True
                break
            moving[i] -= 1
            current -= step
            steps += 1
        if stopped:
            break
    word = word_from_sums(moving)
    check(word[:p] == PREFIX and word[p:d] == (2, 1) * q, "r4_interpolation_retains_slots")
    check(sum(word) == s and len(word) == n, "r4_interpolation_length_total")
    check(all(moving[i] <= caps[i] for i in range(n + 1)), "r4_interpolation_all_barriers")
    check(current == numerator(word), "r4_interpolation_ordered_numerator")
    gap_num = current - required
    gap = F(gap_num, 1 << s)
    check(0 < gap < gamma / 6 < F(1, 3), "r4_strict_formal_near_completion")
    check((3**n * source + current) % (1 << (s + 1)) != 1 << s,
          "r4_full_terminal_odd_source_filter_fails")
    representative = ((1 << s) - current) * pow(3**n, -1, 1 << (s + 1)) % (1 << (s + 1))
    check(v2(gap_num) == v2(source - representative), "r4_two_source_precision_computations")
    matching_bits = v2(gap_num)
    check(matching_bits == 55, "r4_verified_matching_source_bits")
    formal = F(source)
    for exponent in word:
        formal = (3 * formal + 1) / (1 << exponent)
        check(formal > target, "r4_direct_formal_original_target_guard")
    check(formal - Y == gap, "r4_direct_endpoint_gap")
    return {
        "parameters": {"r": r, "L": L, "p": p, "t": t, "n": n, "m": m, "s": s},
        "gamma": record_fraction(gamma), "lambda": record_fraction(lam),
        "central_lower_offset": record_fraction(lower), "central_upper_offset": record_fraction(upper),
        "first_eligible_endpoint": str(Y), "first_eligible_endpoint_offset": record_fraction(yoff),
        "first_eligible_endpoint_headroom": record_fraction(yoff - lower),
        "threshold_controls": rows,
        "one_below_threshold_formal_control": {
            "q": q, "pattern": "all (2,1)", "unit_coordinate_decreases": steps,
            "word": list(word), "endpoint_gap": record_fraction(gap),
            "matching_source_bits": matching_bits, "required_full_source_bits": s + 1,
            "full_source_filter_passes": False,
            "all_formal_original_target_guards_pass": True,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    extrema = exhaustive_extrema()
    constants = constants_and_cut()
    r4 = residual_r4()
    dependencies = [
        HERE / "LONG_SWITCH_EXCLUSION.md", Path(__file__).resolve(),
        PREVIOUS / "AGGREGATE_LOSS_CALIBRATION.md",
        PREVIOUS / "rotation_receipt.json",
        PREVIOUS / "FINITE_DECODER_OBSTRUCTION.md",
    ]
    receipt = {
        "status": "passed",
        "scope": "Exact controls for sharp formal slot-prefix endpoints and conditional critical-central exclusion; no full source coverage or descent theorem.",
        "assertion_count": sum(CHECKS.values()), "assertions": dict(CHECKS),
        "exhaustive_small_classes": extrema, "threshold_and_cut": constants,
        "one_actual_source_r4_calibration": r4,
        "sha256": {str(path.relative_to(HERE.parent.parent)): sha256(path.read_bytes()).hexdigest()
                   for path in dependencies},
        "limitations": [
            "Uniform theorems rely on written proofs, not finite extrapolation.",
            "The r=4 near-completion is formal and fails the full source filter.",
            "The q=123 r=4 bound excludes eligible integer endpoints; q=124 excludes the whole real band.",
            "No huge ordinary source outside r=4 is materialized, and no Lean suite is replayed.",
        ],
    }
    encoded = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
        print(json.dumps({"status": "passed", "assertions": receipt["assertion_count"],
                          "output": str(args.output), "small_class_counts": extrema["counts"],
                          "r4_matching_source_bits": r4["one_below_threshold_formal_control"]["matching_source_bits"]}))
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
