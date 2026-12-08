#!/usr/bin/env python3
"""Independent boundary controls for candidate heights and full exposure."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "research_directions").is_dir())
COMPONENT = HERE.parent
COUNTS = Counter()
PREFIX = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
RATE = F(211, 19440)


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(n):
    if n <= 0:
        raise ValueError("positive input required")
    return (n & -n).bit_length() - 1


def barrier(L, i):
    return (3 ** (L + i + 2)).bit_length() - L - 8


def candidate_controls():
    # These sharp algebraic examples are not prescribed-source candidates.
    for power in (1, 4, 9):
        Q = 2 ** power
        for common in (1, 3, 9, 21):
            w, eta = 2 * common, F(common, Q)
            E = common * (2 * Q - 1)
            labels = (4 * common + 1, 6 * common + 1)
            cofactors = tuple(Q * (Y - 1) - E for Y in labels)
            check(all(Y % 6 in (1, 5) for Y in labels),
                  "sharp_generic_candidate_boundary")
            check(cofactors == (Q * (eta + w), Q * (eta + 2 * w)),
                  "sharp_generic_candidate_boundary")
            check(gcd(*cofactors) == common == (labels[1] - labels[0]) // 2,
                  "sharp_generic_candidate_boundary")
            reduced = tuple(M // common for M in cofactors)
            check(reduced == (2 * Q + 1, 4 * Q + 1)
                  and min(reduced).bit_length() == power + 2,
                  "sharp_generic_candidate_boundary")
            check(1 < F(cofactors[1], cofactors[0]) < 2
                  and min(reduced) > 2 * Q,
                  "sharp_generic_candidate_boundary")

    # Test the affine band endpoints before integer rounding. The nonzero
    # incoming carry must be subtracted, not silently reset.
    for gamma, gamma_p, e_p, H in (
        (F(3, 2), F(25), F(7), F(80)),
        (F(7, 4), F(29), F(7, 3), F(100)),
        (F(9, 8), F(49, 2), F(11, 7), F(1000)),
    ):
        lam = gamma / gamma_p
        x = gamma_p * (2 ** 12 + e_p)
        w = (lam / 3 + gamma * H / 3 - 62 * gamma / 3 - 1 - lam) / 3
        lo = lam * x + 1 + lam + w
        hi = lo + w
        lower = (H - 62) / 9 + F(2, 3) / gamma + F(7, 9) / gamma_p
        upper = 2 * (H - 62) / 9 + F(1, 3) / gamma + F(5, 9) / gamma_p
        check(w > 0 and lo / gamma - 2 ** 12 - e_p == lower,
              "carry_corridor_with_nonzero_incoming_term")
        check(hi / gamma - 2 ** 12 - e_p == upper,
              "carry_corridor_with_nonzero_incoming_term")
        check(upper - lower == w / gamma,
              "carry_corridor_with_nonzero_incoming_term")
        check(lower - F(1, 3) / gamma_p
              == (H - 62) / 9 + F(2, 3) / gamma + F(4, 9) / gamma_p,
              "carry_corridor_with_nonzero_incoming_term")


def source_and_clock_controls():
    # An independent shortcut-step replay, not a call to an author's driver.
    L = 163
    numerator = 3 ** (L + 2) + 13
    z, rem = divmod(numerator, 128)
    check(rem == 0 and z % 2 == 1, "actual_base_shortcut_clock")
    N, state = 2 ** L - 1, 2 * z
    odd_records, first_below = [], None
    for time in range(1, 437):
        state = state // 2 if state % 2 == 0 else (3 * state + 1) // 2
        if first_below is None and state < N:
            first_below = (time, state)
        if state % 2:
            odd_records.append((time, state))
    check(odd_records[0] == (1, z), "actual_base_shortcut_clock")
    letters = tuple(odd_records[i + 1][0] - odd_records[i][0]
                    for i in range(len(odd_records) - 1))
    check(letters[:16] == PREFIX, "actual_base_shortcut_clock")
    check(first_below[0] == 435
          and first_below[1] == 2 * odd_records[216][1],
          "actual_base_shortcut_clock")
    check(odd_records[216][0] == 436
          and all(y >= N for _, y in odd_records[:216])
          and odd_records[216][1] < N,
          "actual_base_shortcut_clock")
    check(odd_records[216][0] - 1 == 435
          and barrier(L, 216) == 433,
          "actual_base_shortcut_clock")
    totals = [0]
    for letter in PREFIX:
        totals.append(totals[-1] + letter)
    ordered = sum(3 ** (15 - j) * 2 ** totals[j] for j in range(16))
    cofactor = 13 * 3 ** 16 + 128 * ordered
    check(totals[-1] == 51
          and 2 ** 58 * odd_records[16][1] == 3 ** 181 + cofactor,
          "actual_base_ordered_cofactor")
    return totals, letters[16]


def partition(totals, cut, start=16, L=163):
    result, a = [], start
    while a <= cut:
        b = next((i for i in range(a + 1, cut + 1)
                  if totals[i] > barrier(L, a)), cut + 1)
        c = b - 1
        ell, undershoot = c - a, barrier(L, a) - totals[c]
        sigma = barrier(L, c) - totals[c]
        charged = ell <= 3 and undershoot + ell <= 4 and 0 <= sigma <= 5
        result.append((a, b, WEIGHTS[sigma] if charged else 0,
                       barrier(L, a) - totals[a]))
        a = b
    return result


def formal_boundary_controls(prefix_totals, actual_next_letter):
    L, p, n = 163, 16, 346
    m, q, Q = n - p, p + 3 * (n - p) // 4, n - 1
    mu = RATE + F(111637, 11197440) * F(24, 41)
    boundary = F(1, 9) + F(111637, 11197440) - RATE
    records = []
    for depth in (1, 5, 31):
        totals = prefix_totals + [barrier(L, i) - depth
                                  for i in range(p + 1, n)] + [barrier(L, n)]
        check(all(totals[i] > totals[i - 1] for i in range(1, n + 1))
              and all(totals[i] <= barrier(L, i) for i in range(n + 1)),
              "formal_fixed_depth_full_exposure")
        check(totals[p + 1] - totals[p] != actual_next_letter,
              "formal_profiles_explicitly_not_actual")
        cofactors = [13]
        for incoming in totals[:-1]:
            cofactors.append(3 * cofactors[-1] + 2 ** (incoming + 7))
        carry = [F(2 ** L * C, 3 ** (L + i + 2))
                 for i, C in enumerate(cofactors)]
        increments = [F(2 ** (L + totals[i] + 7), 3 ** (L + i + 3))
                      for i in range(n)]
        blocks = partition(totals[:n], Q)
        check([i for a, b, _, _ in blocks for i in range(a, b)]
              == list(range(p, n)),
              "formal_fixed_depth_full_exposure")
        check(sum((increments[i] for i in range(p, n)), F(0))
              == carry[n] - carry[p],
              "full_cofactor_telescope")
        check(all(carry[b] - carry[a]
                  <= RATE * (b - a) + F(weight, 311040)
                  for a, b, weight, _ in blocks),
              "formal_fixed_depth_full_exposure")
        weight = sum(row[2] for row in blocks)
        cutoff = sum(row[2] for row in blocks if row[3] <= 9)
        check(carry[n] - carry[p] <= RATE * m + F(weight, 311040),
              "formal_fixed_depth_full_exposure")
        check(carry[n] - carry[p + 1]
              <= mu * (m - 1) + F(cutoff, 311040) + boundary,
              "formal_fixed_depth_cutoff9")
        check(carry[n] - carry[n - 1] == increments[n - 1] > 0
              and carry[p + 1] - carry[p] == increments[p] > 0,
              "both_boundary_visits_included_once")
        altered = totals[:-1] + [totals[-2] + 1000]
        check(partition(altered, Q) == blocks
              and 3 * cofactors[-2] + 2 ** (altered[n - 1] + 7) == cofactors[n],
              "no_final_valuation_used_by_upper_ledger")
        if depth == 1:
            old = partition(totals, q)
            restarted_tail = partition(totals, Q, q + 1)
            wrong_sum = sum(b[2] for b in old + restarted_tail)
            check(weight == 15372064 and wrong_sum == 15451712
                  and wrong_sum - weight == 79648,
                  "wrong_old_plus_restarted_tail_negative_control")
            check(old[-1][:2] == (263, 264)
                  and (263, 265) in [b[:2] for b in blocks],
                  "wrong_old_plus_restarted_tail_negative_control")
        records.append({"formal_depth": depth, "weight": weight,
                        "cutoff9_weight": cutoff,
                        "actual_prescribed_continuation": False})
    return records


def envelope_controls():
    lower_rate, lower_constant = F(7159, 90000), F(603159, 90000)
    rho = F(111637, 11197440)
    mu, boundary = RATE + rho * F(24, 41), F(1, 9) + rho - RATE
    records = []
    for name, price, base, offset, expected_threshold in (
        ("all_weight", F(21000), RATE, F(0), 5704),
        ("all_count", F(100304, 5), RATE, F(0), 1598),
        ("cutoff9_weight", F(19500), mu, boundary - mu, 42047),
        ("cutoff9_count", F(100304, 6), mu, boundary - mu, 747),
    ):
        slope = lower_rate - base - price / 311040
        intercept = lower_constant + offset
        threshold = intercept // slope + 1
        check(slope > 0 and threshold == expected_threshold,
              "independent_exact_threshold_arithmetic")
        check(slope * threshold - intercept > 0
              > slope * (threshold - 1) - intercept,
              "independent_exact_threshold_arithmetic")
        records.append({"name": name, "first_positive_integer": threshold,
                        "slope": str(slope), "intercept": str(intercept)})
    check(311040 * (lower_rate - RATE) == F(2670688, 125)
          and 311040 * (lower_rate - mu) == F(300585374, 15375),
          "independent_exact_threshold_arithmetic")
    return records


def incoming_state_boundary_controls():
    ratio = F(2, 3)
    # Deliberately separate ordinary odd starts, not source trajectories.
    for incoming, length in ((11, 3), (7, 3), (31, 3), (15, 5)):
        y, totals, letters = incoming, [0], []
        h = v2(incoming + 1)
        for _ in range(length):
            raw = 3 * y + 1
            letter = v2(raw)
            letters.append(letter)
            totals.append(totals[-1] + letter)
            y = raw >> letter
        inverse = [F(2 ** totals[i], 3 ** i) for i in range(length + 1)]
        future = sum(inverse[1:length], F(0)) / 3
        minimal = ratio - ratio ** length
        impulses = [inverse[i] - ratio * inverse[i - 1]
                    for i in range(1, length)]
        excess = sum((impulses[i - 1] * (1 - ratio ** (length - i))
                      for i in range(1, length)), F(0))
        check(future == minimal + excess and all(j >= 0 for j in impulses),
              "incoming_state_endpoint_boundaries")
        if h < length:
            correction = ratio ** h - ratio ** length
            check(future >= minimal + correction,
                  "incoming_state_endpoint_boundaries")
            if incoming == 11:
                check(future == minimal + correction,
                      "forced_correction_can_be_exact")
        elif h == length:
            reduced_incoming = (incoming + 1) // 2 ** length
            check(future == minimal
                  and y * 2 ** (totals[-1] - length)
                  == 3 ** length * reduced_incoming - 1
                  and v2(3 ** length * reduced_incoming - 1)
                  == totals[-1] - length,
                  "h_equals_horizon_terminal_oddness")
        else:
            check(totals[-1] == length and letters == [1] * length,
                  "h_exceeds_horizon_total_obstruction")


def short_vector(E, B):
    # Adjacent-gap construction, independent of the author's bin routine.
    bound, modulus = 2 ** (B // 2), 2 ** B
    residues = sorted((k * E % modulus, k) for k in range(bound + 1))
    left, right = min(zip(residues, residues[1:]),
                      key=lambda pair: pair[1][0] - pair[0][0])
    u, v = right[1] - left[1], left[0] - right[0]
    return (u, v) if u > 0 else (-u, -v)


def anchor_and_selection_controls():
    check(3 ** 15 < 2 ** 24 and 3 ** 2 > 2 ** 3,
          "fifteen_step_integer_envelope")
    a, depth = 23, 5
    slack = [barrier(163, a + i) - barrier(163, a) + depth - 2 * i
             for i in range(15)]
    check(slack[0] == 5 and min(slack) == slack[-1] == 0,
          "fourteen_steps_are_insufficient_negative_control")
    check(barrier(163, a + 15) - barrier(163, a) + 5 < 30,
          "fifteen_step_integer_envelope")
    for L in (163, 164, 165, 166, 167, 256, 1000, 1000000):
        p, n, late = 16, 17 * L // 8, (L + 2) // 3
        m = n - p
        minimum_blocks = 21000 * m // 100304 + 1
        excluded = late - p + 14
        usable_late = minimum_blocks - excluded
        check(late > p and n - 15 >= late and m >= 2 * L - 16,
              "terminal_anchor_integer_boundaries")
        check(usable_late == 21000 * m // 100304 + 3 - late > 0,
              "terminal_anchor_integer_boundaries")
        check(F(21000 * m, 100304) - (late - 2)
              >= F(25696 * L - 606784, 300912) > 0,
              "terminal_anchor_integer_boundaries")
        cap = F(1297 * L, 328) + F(171, 41)
        check(cap < 4 * L and F(3, 2) * (L + late + 2) > 2 * L,
              "late_anchor_source_power_envelope")
    L, n = 163, 346
    Bmax, a = barrier(L, n) + 8, (L + 2) // 3
    E = 3 ** (L + a + 2)
    for B in (2, 3, 4, 5, 9, 10, 16):
        u, v = short_vector(E, B)
        check(1 <= u <= 2 ** (B // 2)
              and 0 < abs(v) < 2 ** ((B + 1) // 2)
              and (u * E + v) % 2 ** B == 0,
              "independent_adjacent_gap_vectors")
        check(u * E + v > 0, "late_anchor_nonvanishing")
        if u % 2 == 0:
            lost = v2(u)
            check(v2(abs(v)) == lost
                  and ((u * E + v) >> lost) % 2 ** (B - lost) == 0,
                  "even_reduction_loses_precision")
    for B in (Bmax - 1, Bmax):
        check(2 ** ((B + 1) // 2) <= 2 ** (2 * L) < E,
              "late_anchor_nonvanishing_at_full_precision")
    early_E = 3 ** (L + 16 + 2)
    check(early_E < 2 ** ((Bmax + 1) // 2)
          and 1 <= 2 ** (Bmax // 2),
          "early_anchor_box_allows_exact_zero_negative_control")
    # This is a genuine source exponent, but no actual survivor or
    # coefficient realization at the declared full endpoint is asserted.
    check(1 * early_E + (-early_E) == 0,
          "early_anchor_box_allows_exact_zero_negative_control")


def main():
    candidate_controls()
    prefix_totals, actual_next = source_and_clock_controls()
    profiles = formal_boundary_controls(prefix_totals, actual_next)
    gaps = envelope_controls()
    incoming_state_boundary_controls()
    anchor_and_selection_controls()
    controls = {
        "status": "passed", "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "independent_formal_profiles": profiles,
        "thresholds": gaps,
        "scope": {
            "candidate_sharpness_examples_are_generic_algebra": True,
            "actual_base_shortcut_replay_ends_at_time": 436,
            "formal_fixed_depth_profiles_assert_actualness": False,
            "incoming_state_controls_are_prescribed_sources": False,
            "early_zero_box_asserts_actual_critical_survival": False,
            "nonbase_full_source_materialized": False,
            "new_source_weight_bound": False,
            "historical_suite_or_Lean_replay": False,
        },
    }
    control_path = HERE / "arithmetic_controls.json"
    control_path.write_text(json.dumps(controls, indent=2, sort_keys=True) + "\n")

    canonical = {}
    bound = set()
    canonical_binding_count = 0
    for part in ("strategy", "dynamics"):
        receipt_path = COMPONENT / part / "validation.json"
        receipt = json.loads(receipt_path.read_text())
        if receipt["status"] != "passed":
            raise AssertionError("canonical receipt status: " + part)
        for relative, expected in receipt["sha256"].items():
            path = ROOT / relative
            if sha256(path.read_bytes()).hexdigest() != expected:
                raise AssertionError("canonical receipt hash: " + relative)
            bound.add(path)
            canonical_binding_count += 1
        bound.add(receipt_path)
        canonical[part] = receipt["assertions"]
    bound.update({
        COMPONENT / "NEXT_SOURCE_STEP.md",
        COMPONENT / "selection_fragment.tex",
        COMPONENT / "arithmetic/ENDPOINT_PRECISION_AND_HEIGHT.md",
        ROOT / "research_directions/precision-constrained-lattice-2026-12-08/geometry/ODD_COEFFICIENT_SELECTION.md",
        ROOT / "research_directions/source-cofactor-relations-2026-12-08/arithmetic/SMALL_COMBINATION_CERTIFICATE.md",
        HERE / "ARITHMETIC_REVIEW.md",
        Path(__file__).resolve(),
        control_path,
    })
    for path in bound:
        if path.suffix in (".md", ".tex", ".py"):
            if any(byte < 32 and byte not in (9, 10, 13)
                   for byte in path.read_bytes()):
                raise AssertionError("unexpected control character: " + str(path))
    hashes = {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
              for path in sorted(bound)}
    receipt = {
        "status": "accepted_with_stated_hypotheses",
        "independent_assertions": controls["assertions"],
        "sha256": hashes,
        "canonical_receipts": {
            "assertions_inspected_not_added_to_independent_total": canonical,
            "input_hash_entries_checked": canonical_binding_count,
            "author_drivers_replayed_by_this_review": False,
        },
        "limitations": [
            "The ordinary proofs establish the uniform statements; these are focused finite controls.",
            "Candidate labels are alternatives, not simultaneous actual endpoint relations.",
            "The companion arithmetic proof is an authored dependency, not independently reviewed here.",
            "No actual-source charge bound, small-pair existence theorem, universal Collatz proof, external peer review or Lean replay is claimed.",
        ],
    }
    (HERE / "arithmetic_review.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"],
                      "independent_assertions": controls["assertions"],
                      "bindings": len(hashes),
                      "canonical_input_hash_entries_checked": canonical_binding_count},
                     sort_keys=True))


if __name__ == "__main__":
    main()
