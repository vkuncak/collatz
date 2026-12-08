#!/usr/bin/env python3
"""Targeted exact controls for delayed formal ramps; no actual-tail claim."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
FROZEN = ROOT / 'research_directions/source-cover-continuation-2026-12-08/cover'
spec = importlib.util.spec_from_file_location('frozen_cap_controls', FROZEN / 'verify_cap_covers.py')
assert spec is not None and spec.loader is not None
cap = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cap)

COUNTS: Counter[str] = Counter()
ASSERTIONS = 0
W, CB, CG = 108477, 1530000, 60000
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)


def check(condition: bool, category: str, detail: object = '') -> None:
    global ASSERTIONS
    ASSERTIONS += 1
    COUNTS[category] += 1
    if not condition:
        raise AssertionError((category, detail))


def ceilq(value: Q) -> int:
    return -((-value.numerator) // value.denominator)


def source_barriers(L: int) -> tuple[list[int], int]:
    m = 17 * L // 8 - 16
    power = 3 ** (L + 18)
    B = []
    for h in range(m + 1):
        B.append(power.bit_length() - 1 - L - 7)
        if h < m:
            power *= 3
    return B, power


def bounded_completion(B: list[int], prefix: list[int]) -> tuple[list[int], int, int]:
    """Preserve prefix; reach delta=1 using increments <=3; finish total."""
    e = len(prefix) - 1
    T = prefix.copy()
    initial_slack = B[e] - T[e]
    if initial_slack == 0:
        while B[len(T) - 1] - T[-1] != 1:
            T.append(T[-1] + 1)
    else:
        while B[len(T) - 1] - T[-1] != 1:
            i = len(T)
            T.append(min(T[-1] + 3, B[i] - 1))
    a = len(T) - 1
    for h in range(a + 1, len(B) - 1):
        T.append(B[h] - 1)
    T.append(B[-1])
    return T, a, initial_slack


def protected_prefix(B: list[int], e: int, style: str) -> list[int]:
    T = [51]
    for h in range(1, e + 1):
        if style == 'minimal':
            value = T[-1] + 1
        elif style == 'triple':
            value = min(T[-1] + 3, B[h])
        elif style == 'mixed':
            value = min(T[-1] + (1, 3, 2, 1, 2)[h % 5], B[h])
        elif style == 'barrier':
            value = B[h]
        elif style == 'slack_one':
            value = B[h] - 1
        else:
            raise ValueError(style)
        T.append(value)
    return T


def offset_numerator(T: list[int]) -> int:
    result = 1 << T[0]
    for value in T[1:-1]:
        result = 3 * result + (1 << value)
    return result


def band_margins(L: int, B: list[int], T: list[int], final_power: int) -> tuple[int, int, int]:
    """Return positive-numerator tests for W, C-B_-, B_+-C."""
    m, s = len(B) - 1, B[-1]
    upper = [51] + B[1:]
    A_scaled = offset_numerator(upper) << (L + 7)
    C_scaled = offset_numerator(T) << (L + 7)
    c_scaled = 62 * (final_power // 3)
    a_scaled = ((1 << s) + (3 ** m << 51)) << (L + 7)
    return (A_scaled - c_scaled - a_scaled,
            3 * C_scaled - A_scaled + c_scaled - 2 * a_scaled,
            2 * A_scaled - 2 * c_scaled + a_scaled - 3 * C_scaled)


def reciprocal_mass(L: int, T: list[int], d: int) -> Q:
    numerator = 0
    for value in T[1:d + 1]:
        numerator = 3 * numerator + (1 << (L + 7 + value))
    return Q(numerator, 3 ** (L + 18 + d))


def encoded_runs(T: list[int]) -> list[tuple[int, int, int]]:
    """Return (start, bit, length), including initial0 and terminal1."""
    bits = [0]
    for valuation in list(P) + [T[h] - T[h - 1] for h in range(1, len(T))]:
        bits.append(1)
        bits.extend([0] * (valuation - 1))
    bits.append(1)
    runs = []
    start = 0
    for i in range(1, len(bits) + 1):
        if i == len(bits) or bits[i] != bits[start]:
            runs.append((start, bits[start], i - start))
            start = i
    return runs


def constants() -> None:
    check(3 ** 5 < 2 ** 8, 'integer_power_inputs')
    check(3 ** 2 > 2 ** 3, 'integer_power_inputs')
    check(3 ** 12 > 2 ** 19, 'integer_power_inputs')
    check(3 ** 34 < 2 ** 54, 'integer_power_inputs')
    check(CB - 10 * W - CG == 385230, 'rational_constants')
    alpha, beta = Q(7159, 10000), Q(36341, 50000)
    check(alpha * 50000 == 35795 and (alpha + 2 * beta) * 50000 == W,
          'rational_constants')
    check((245 + Q(9, 5)) * 50000 == 12340000, 'rational_constants')
    check(Q(35795 * 17, 8) - Q(2 * W, 3) == Q(29971, 8), 'rational_constants')
    check(Q(29971 * 3500, 8) - 644310 == Q(24936005, 2), 'rational_constants')
    check(Q(29971 * 3500, 8) - 644310 > 12340000, 'rational_constants')
    check(Q(3, 4) - Q(16, 51) == Q(89, 204), 'rational_constants')
    check(Q(16 * 17, 51) + Q(3, 4) == Q(73, 12), 'rational_constants')
    # Preserve the preceding chat-only benchmark with its exact threshold.
    margin = Q(3 * W, 4) - 72682 - Q(W, 100) - Q(CB + CG, 250)
    offset = Q(3 * W, 4) + 3010000 - 72682
    check(margin == Q(61549, 50) and offset == Q(12074703, 4), 'preserved_targets')
    check(ceilq(offset / margin) == 2453, 'preserved_targets')
    check(margin * 2453 - offset == Q(91819, 100), 'preserved_targets')
    check(alpha / 4 - beta / 6 == Q(34703, 600000), 'preserved_targets')
    check(Q(34703, 600000) + Q(304, 15) == Q(4064901, 200000), 'preserved_targets')
    occupation_margin = Q(233093, 9000000) - Q(1, 40)
    occupation_offset = Q(21603677, 1000000)
    check(ceilq(occupation_offset / occupation_margin) == 24025, 'preserved_targets')
    check(occupation_margin * 24025 - occupation_offset == Q(77, 562500), 'preserved_targets')


def check_restart_witnesses(B: list[int], T: list[int]) -> None:
    F = cap.farthest_linear(B, T)
    d = len(B) - 1
    candidates = [(a, end) for a, end in enumerate(F)
                  if end > a and end - a <= 32 and end + 2 <= d]
    witnesses = []
    for a, end in candidates:
        bad = [i for i in (end + 1, end + 2)
               if T[i] > B[a] - 1 + (3 * (i - a) + 1) // 2]
        witnesses.append(bool(bad) and any(B[i] - T[i] <= 3 for i in bad))
    check(all(witnesses), 'restart_witness_profiles', (len(B), len(candidates)))


def small_tail_controls() -> int:
    profiles = 0
    for exponent in (1, 5, 12, 19):
        for e, initial_slack in ((0, 3), (4, 3), (20, 40)):
            B = cap.barrier(exponent, e + 18)
            T = [-initial_slack]
            for h in range(1, e + 1):
                T.append(min(T[-1] + (1, 3, 2)[h % 3], B[h] - 1))
            prefix = T.copy()
            T += [B[h] - 1 for h in range(e + 1, len(B))]
            check(all(T[h] > T[h - 1] and T[h] <= B[h]
                      for h in range(1, len(B))), 'small_formal_profiles')
            full = cap.score_reference(B, T, W, CB, CG)
            early = cap.score_reference(B[:e + 1], prefix, W, CB, CG)
            check(full == early, 'independent_schedule_enumerations', (exponent, e))
            check(full == cap.score_linear(B, T, W, CB, CG), 'small_score_crosschecks')
            F = cap.farthest_reference(B, T)
            check(all(end <= e or end - a <= 10 for a, end in enumerate(F)),
                  'crossing_block_controls', (exponent, e))
            check_restart_witnesses(B, T)
            profiles += 1
    # With no block charge the conclusion is false: the negative control
    # ensures that deletion has not silently discarded a genuine reward.
    B = cap.barrier(5, 24)
    T = [B[0] - 1] + [value - 1 for value in B[1:]]
    check(cap.score_reference(B, T, 1, 0, 0) > 0, 'negative_cost_control')
    return profiles


def full_horizon_controls() -> list[dict[str, object]]:
    records = []
    # These are finite algebra controls, not nonbase certified trajectories.
    for L in (3501, 4375, 13123):
        B, power = source_barriers(L)
        m, d = len(B) - 1, 3 * (len(B) - 1) // 4
        for e, style in ((0, 'minimal'), (L // 6, 'minimal'),
                         (L // 6, 'triple'), (L // 6, 'mixed'),
                         (L // 6, 'barrier'), (L // 6, 'slack_one')):
            prefix = protected_prefix(B, e, style)
            T, a, entry = bounded_completion(B, prefix)
            detail = (L, e, style)
            check(T[:e + 1] == prefix, 'protected_prefixes', detail)
            check(len(T) == m + 1 and T[-1] == B[-1], 'full_horizon_profiles', detail)
            check(all(T[h] > T[h - 1] and T[h] <= B[h]
                      for h in range(1, m + 1)), 'full_horizon_profiles', detail)
            check(all(1 <= T[h] - T[h - 1] <= 3 for h in range(e + 1, m + 1)),
                  'bounded_future_valuations', detail)
            check(all(T[h] == B[h] - 1 for h in range(a, m)),
                  'persistent_slack_one', detail)
            if entry >= 1:
                check(a - e <= ceilq(Q(5 * (entry - 1), 7)), 'ramp_hitting_bounds', detail)
                check(all(T[e + h] == min(T[e] + 3 * h, B[e + h] - 1)
                          for h in range(1, m - e)), 'closed_ramp_formula', detail)
            else:
                check(a - e in (1, 2), 'zero_slack_joins', detail)
            check(3 * a < 2 * L and a < d < m - 1, 'effective_horizon_bounds', detail)
            check(35795 * (m - 1) - W * a >= 12340000, 'endpoint_window_bounds', detail)
            margins = band_margins(L, B, T, power)
            check(all(value > 0 for value in margins), 'exact_real_band_comparisons', detail)
            full_score = cap.score_linear(B[:d + 1], T[:d + 1], W, CB, CG)
            early_score = cap.score_linear(B[:a + 1], T[:a + 1], W, CB, CG)
            check(full_score == early_score, 'full_score_tail_deletions', detail)
            check(full_score < 72682 * (m - 1) + 2950000, 'published_score_failures', detail)
            F = cap.farthest_linear(B[:d + 1], T[:d + 1])
            check(all(end <= a or end - start <= 10 for start, end in enumerate(F)),
                  'crossing_block_controls', detail)
            slacks = [B[h] - T[h] for h in range(1, d + 1)]
            E = [sum(delta <= v for delta in slacks) for v in range(4)]
            omega = 8 * E[0] + 4 * E[1] + 2 * E[2] + E[3]
            check(E[3] >= d - a and omega >= 7 * (d - a), 'occupation_controls', detail)
            check(Q(d - a) > Q(89 * m, 204) - Q(73, 12), 'occupation_controls', detail)
            mass = reciprocal_mass(L, T, d)
            check(mass >= Q(7159 * (d - a), 20000) - Q(3, 10),
                  'reciprocal_mass_controls', detail)
            check(mass > Q(34703 * (m - 1), 600000) - Q(304, 15),
                  'reciprocal_target_failures', detail)
            check_restart_witnesses(B[:d + 1], T[:d + 1])
            if e == 0:
                runs = encoded_runs(T)
                check(max(k for _, bit, k in runs if bit == 0) <= 5,
                      'complete_finite_zero_run_controls', detail)
                check(max(k for _, bit, k in runs if bit == 1) <= 2,
                      'complete_finite_one_run_controls', detail)
                # r=4 is the weakest right side. This checks the formal
                # necessary inequality, not actual parity of real states.
                check(all(start + k + 6 < 2 * 10**16 * 5 * (start + 1)
                          for start, _, k in runs),
                      'all_pointwise_run_controls', detail)
            records.append({'L': L, 'm': m, 'protected_length': e, 'style': style,
                            'entry_slack': entry, 'slack_one_boundary': a,
                            'published_score': full_score, 'shallow_count': E[3],
                            'weighted_occupation': omega,
                            'band_margin_numerator_bit_lengths': [v.bit_length() for v in margins]})
    return records


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=HERE / 'validation.json')
    args = parser.parse_args()
    constants()
    small_count = small_tail_controls()
    records = full_horizon_controls()
    dependencies = [
        HERE / 'PROVENANCE_AND_TARGETS.md', HERE / 'DELAYED_BOUNDED_RAMP.md',
        HERE / 'SOURCE_ENTRY_REVIEW.md',
        HERE / 'report_fragment.tex', Path(__file__).resolve(),
        FROZEN / 'CANONICAL_CAP_COVERS.md', FROZEN / 'verify_cap_covers.py',
        ROOT / 'research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md',
        ROOT / 'research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md',
        ROOT / 'research_directions/source-contract-tests-2026-12-08/FINITE_DECODER_OBSTRUCTION.md',
        ROOT / 'research_directions/structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md',
    ]
    for path in dependencies:
        data = path.read_bytes()
        check(b'\x0c' not in data, 'source_text_controls', str(path.relative_to(ROOT)))
    receipt = {
        'status': 'passed', 'assertions': ASSERTIONS, 'categories': dict(sorted(COUNTS.items())),
        'baseline': '913aeaf033f797d4ae8affca5af1586c51fec18e',
        'scope': 'Finite exact controls for formal delayed ramps; no nonbase source replay, actual tail, Lean, or historical suite.',
        'small_independent_profiles': small_count, 'full_horizon_profiles': records,
        'sha256': {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in dependencies},
    }
    args.output.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': receipt['status'], 'assertions': ASSERTIONS,
                      'small_profiles': small_count, 'full_profiles': len(records),
                      'receipt': str(args.output.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
