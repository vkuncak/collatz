#!/usr/bin/env python3
"""Exact finite controls for the interrupted-envelope endpoint theorem.

Uniform claims are proved in INTERRUPTED_ENVELOPES.md. Enumeration tests
the optimizer and rational identities; it is not a proof by extrapolation.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
ALPHA = F(7159, 10000)
BETA = F(36341, 50000)
CHECKS: Counter[str] = Counter()


def check(value: bool, label: str) -> None:
    if not value:
        raise AssertionError(label)
    CHECKS[label] += 1


def compositions(total: int, length: int):
    """Enumerate positive compositions independently by cut positions."""
    for cuts in combinations(range(1, total), length - 1):
        boundaries = (0, *cuts, total)
        yield tuple(b - a for a, b in zip(boundaries, boundaries[1:]))


def evaluate(word: tuple[int, ...]) -> tuple[list[int], int]:
    total = numerator = 0
    sums = [0]
    for exponent in word:
        numerator = 3 * numerator + (1 << total)
        total += exponent
        sums.append(total)
    return sums, numerator


def differences(sums: list[int]) -> tuple[int, ...]:
    return tuple(b - a for a, b in zip(sums, sums[1:]))


def schedule_positions(schedule: tuple[tuple[int, int], ...]) -> set[int]:
    return {i for a, b in schedule for i in range(a + 1, b + 1)}


def gap_count(n: int, occupied: set[int]) -> int:
    return sum(i not in occupied and (i == 1 or i - 1 in occupied)
               for i in range(1, n))


def capped_profile(caps: list[int], schedule: tuple[tuple[int, int], ...]) -> list[int]:
    result = [0] + caps[1:]
    for a, b in schedule:
        for h in range(1, b - a + 1):
            result[a + h] = caps[a] - 1 + (3 * h + 1) // 2
    return result


def exact_model(base: int, slack: int, n: int):
    shift = (3 ** base).bit_length() - 1 - slack
    caps = [(3 ** (base + i)).bit_length() - 1 - shift for i in range(n + 1)]
    weights = [F(1 << ((3 ** (base + i)).bit_length() - 1), 3 ** (base + i))
               for i in range(n + 1)]
    s = caps[n]
    lam = F(3 ** n, 1 << s)
    gamma = F(3 ** (base + n), 1 << (shift + s))
    return caps, weights, s, lam, gamma


def exhaustive_models() -> dict:
    counts: Counter[str] = Counter()
    representative_schedules = []
    for base in (5, 12):
        for slack in (1, 3):
            for n in range(3, 9):
                caps, weights, s, lam, gamma = exact_model(base, slack, n)
                admissible = []
                for word in compositions(s, n):
                    counts['compositions'] += 1
                    sums, value = evaluate(word)
                    if all(sums[i] <= caps[i] for i in range(n + 1)):
                        admissible.append((sums, value))
                        counts['barrier_feasible_compositions'] += 1
                intervals = [(a, b) for a in range(n - 2)
                             for b in range(a + 2, n, 2)]
                schedules = [(interval,) for interval in intervals]
                schedules += [(left, right) for left, right in combinations(intervals, 2)
                              if left[1] <= right[0]]
                for schedule in schedules:
                    occupied = schedule_positions(schedule)
                    profile = capped_profile(caps, schedule)
                    values = [value for sums, value in admissible
                              if all(sums[i] <= profile[i] for i in occupied)]
                    check(bool(values), 'declared_family_nonempty')
                    word = differences(profile)
                    _, maximum_numerator = evaluate(word)
                    check(all(a > 0 for a in word), 'maximum_positive_valuations')
                    check(all(profile[i] <= caps[i] for i in range(n + 1)),
                          'maximum_all_barriers')
                    check(profile[n] == s, 'maximum_terminal_total')
                    check(max(values) == maximum_numerator, 'independently_enumerated_attained_maximum')
                    h_all = sum(weights[1:n], F())
                    h_used = sum((weights[i] for i in occupied), F())
                    residual = F()
                    for a, b in schedule:
                        direct = sum((F(1 << profile[i], 3 ** i) for i in range(a + 1, b + 1)), F())
                        # Divide out the phase normalization, independently of the cap formula.
                        residual_direct = direct * F(1 << ((3 ** base).bit_length() - 1 - slack), 3 ** base)
                        geometric = 10 * weights[a] * (1 - F(8, 9) ** ((b - a) // 2))
                        check(residual_direct == geometric, 'exact_geometric_interval_contribution')
                        check(0 < geometric < 10, 'strict_per_interval_cost')
                        residual += geometric
                    formula = lam / 3 + gamma / 3 * (h_all - h_used + residual)
                    check(F(maximum_numerator, 1 << s) == formula, 'exact_full_maximum_formula')
                    minimum = list(range(n)) + [s]
                    _, minimum_numerator = evaluate(differences(minimum))
                    check(min(values) == minimum_numerator, 'independently_enumerated_attained_minimum')
                    check(F(minimum_numerator, 1 << s) == lam * (1 - F(2, 3) ** n),
                          'exact_minimum_offset')
                    gaps = gap_count(n, occupied)
                    check(gaps <= len(schedule) + 1, 'general_gap_count')
                    if schedule[0][0] == 0:
                        check(gaps <= len(schedule), 'initial_gap_count')
                    counts['families'] += 1
                    counts['family_members_with_multiplicity'] += len(values)
                    counts['one_interval_families' if len(schedule) == 1 else 'two_interval_families'] += 1
                    if len(schedule) == 2 and schedule[0][1] == schedule[1][0]:
                        counts['adjacent_restart_families'] += 1
                    if len(schedule) == 2 and schedule[0][1] < schedule[1][0]:
                        counts['separated_interval_families'] += 1
                    if len(schedule) == 2 and n == 8 and slack == 3:
                        moving = profile.copy()
                        current = maximum_numerator
                        for i in range(1, n):
                            while moving[i] > i:
                                old = moving[i]
                                moving[i] -= 1
                                _, following = evaluate(differences(moving))
                                step = 3 ** (n - 1 - i) * (1 << (old - 1))
                                check(current - following == step, 'interpolation_unit_change')
                                check(F(step, 1 << s) < gamma / 6, 'interpolation_strict_gap')
                                check(all(b > a for a, b in zip(moving, moving[1:])),
                                      'interpolation_positive_increments')
                                check(all(moving[j] <= profile[j] for j in range(n + 1)),
                                      'interpolation_all_caps_retained')
                                current = following
                                counts['interpolation_steps'] += 1
                        check(moving == minimum, 'interpolation_reaches_minimum')
                    if base == 5 and slack == 1 and n == 8:
                        representative_schedules.append({'intervals': list(schedule), 'K': len(occupied), 'G': gaps})
    return {'base_exponents': [5, 12], 'initial_slacks': [1, 3],
            'length_range': [3, 8], 'counts': dict(counts),
            'representative_schedules': representative_schedules}


def threshold_controls() -> dict:
    combined = ALPHA + 2 * BETA
    check(combined == F(108477, 50000), 'combined_slope')
    check(2 * BETA == F(72682, 50000), 'complement_slope')
    check(F(153, 5) + F(6, 5) == F(159, 5), 'generic_interval_penalty')
    check(F(6, 5) + 59 == F(301, 5), 'generic_constant')
    check(F(159, 5) * 50000 == 1590000, 'integer_penalty')
    check(F(301, 5) * 50000 == 3010000, 'integer_constant')
    check(59 * 50000 == 2950000, 'initial_integer_constant')
    check((1590000 + 2950000) // 2 == 2270000, 'single_initial_envelope_threshold_recovered')
    slope = F(3, 4) * combined - 2 * BETA - F(153, 1000)
    intercept = 2 * BETA - F(7, 4) * combined - F(301, 5)
    check(slope == F(4103, 200000), 'linear_restart_budget_slope')
    check(intercept == -F(12508611, 200000), 'linear_restart_budget_intercept')
    check(4103 * 3049 == 12510047 > 12508611, 'uniform_cutoff_integer_premise')
    check((17 * (2 * 3 ** 6 + 1)) // 8 - 16 == 3084 >= 3049,
          'nonbase_progression_enters_domain')
    rows = []
    for m in [*range(3049, 3100), 10**4, 10**6, 2**100]:
        k = 2 * (3 * m // 8)
        j = m // 200
        check(k >= F(3, 4) * m - F(7, 4), 'integer_even_cut_lower_bound')
        check(k <= 3 * m // 4 and k < m - 1, 'retained_cut_and_remaining_suffix')
        check(j >= 1 and 2 * j <= k, 'even_partition_nonempty_domain')
        margin = combined * k - 2 * BETA * (m - 1) - F(153, 5) * j - F(301, 5)
        check(margin >= slope * m + intercept > 0, 'finite_restart_budget_controls')
        if m in (3049, 3084, 10**6, 2**100):
            rows.append({'m': str(m), 'K': str(k), 'maximum_J': str(j), 'margin': str(margin)})
    return {'alpha': str(ALPHA), 'beta': str(BETA), 'sufficient_m': 3049,
            'all_length_slope': str(slope), 'all_length_intercept': str(intercept), 'controls': rows}


def strict_extension() -> dict:
    check(3 ** 12 > 2 ** 19, 'twelve_step_strict_extension_premise')
    caps, _, _, _, _ = exact_model(12, 3, 40)
    schedule = ((0, 12), (12, 30))
    profile = capped_profile(caps, schedule)
    initial_cap_13 = caps[0] - 1 + (3 * 13 + 1) // 2
    check(profile[13] > initial_cap_13, 'restart_leaves_maximal_initial_envelope')
    check(all(a > 0 for a in differences(profile)), 'strict_extension_positive_profile')
    check(all(profile[i] <= caps[i] for i in range(41)), 'strict_extension_all_barriers')
    return {'scope': 'synthetic exact phase control; no prescribed-source actualness assertion',
            'base_exponent': 12, 'initial_slack': 3, 'length': 40,
            'schedule': schedule, 'restart_value_at_13': profile[13],
            'maximal_initial_cap_at_13': initial_cap_13}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    models = exhaustive_models()
    thresholds = threshold_controls()
    extension = strict_extension()
    dependencies = [Path(__file__).resolve(), HERE / 'INTERRUPTED_ENVELOPES.md',
                    HERE.parent / 'source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md',
                    HERE.parent / 'source-contract-tests-2026-12-08/rotation_receipt.json',
                    HERE.parent / 'occupation-and-switch-extensions-2026-12-08/LONG_SWITCH_EXCLUSION.md']
    receipt = {'status': 'passed', 'assertion_count': sum(CHECKS.values()),
               'assertions': dict(CHECKS), 'small_exact_models': models,
               'rational_threshold_controls': thresholds, 'strict_extension_control': extension,
               'sha256': {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in dependencies},
               'limitations': ['Uniform claims rely on written proofs, not finite extrapolation.',
                               'Enumerated words are formal; complete source congruence is not asserted.',
                               'No actual interval partition, uniform crossing, or descent theorem is proved.',
                               'No historical research suite or Lean proof is replayed.']}
    encoded = json.dumps(receipt, indent=2) + '\n'
    if args.output:
        args.output.write_text(encoded)
        print(json.dumps({'status': 'passed', 'assertions': receipt['assertion_count'],
                          'counts': models['counts'], 'output': str(args.output)}))
    else:
        print(encoded, end='')


if __name__ == '__main__':
    main()
