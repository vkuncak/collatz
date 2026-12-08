#!/usr/bin/env python3
"""Targeted exact controls for actual post-stopping source precision."""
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
OLD_PATH = ROOT / 'research_directions/source-carry-upper-bound-2026-12-08/precision/verify_precision.py'
SPEC = importlib.util.spec_from_file_location('frozen_precision', OLD_PATH)
assert SPEC is not None and SPEC.loader is not None
OLD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(OLD)
P, p, t = OLD.P, OLD.P_LENGTH, OLD.P_TOTAL
COUNTS: Counter[str] = Counter()
ASSERTIONS = 0


def check(condition: bool, category: str, detail: object = '') -> None:
    global ASSERTIONS
    ASSERTIONS += 1
    COUNTS[category] += 1
    if not condition:
        raise AssertionError((category, detail))


def fraction_record(value: Q) -> dict[str, str]:
    return {'numerator': str(value.numerator), 'denominator': str(value.denominator)}


def floor_log2(value: Q) -> int:
    assert value > 0
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    power = Q(1 << exponent) if exponent >= 0 else Q(1, 1 << (-exponent))
    if value < power:
        exponent -= 1
    return exponent


def integer_word(value: int, budget: int) -> tuple[tuple[int, ...], Q, int]:
    """Independent ordinary-integer oracle, testing the next exact valuation."""
    assert value > 0 and value & 1 and budget >= 0
    total = 0
    word: list[int] = []
    coefficient = Q(0)
    while True:
        numerator = 3 * value + 1
        a = (numerator & -numerator).bit_length() - 1
        if total + a > budget:
            return tuple(word), coefficient, a
        total += a
        word.append(a)
        value = numerator >> a
        coefficient += Q(1 << total, 3 ** (len(word) + 1))


def refinement_bound(budget: int, old_length: int, added_length: int) -> Q:
    if added_length == 0:
        return Q(0)
    return (Q(1 << (budget - added_length + 1), 3 ** (old_length + 1))
            * (1 - Q(2, 3) ** added_length))


def crossing_certificate(j: int, budget: int, extra_cap: int = 1024) -> dict[str, object]:
    """Resolve the first crossing, using full compatible modular source residues."""
    if extra_cap < 1:
        raise ValueError('additional precision cap must be a positive integer')
    old = OLD.decode_source(j, budget)
    extra = 1
    queries: list[int] = []
    while True:
        queries.append(extra)
        refined = OLD.decode_source(j, budget + extra)
        if refined['length'] > old['length']:
            first_word = refined['word'][:old['length'] + 1]
            omega = sum(first_word) - budget
            exact = OLD.decode_source(j, budget + omega)
            below = OLD.decode_source(j, budget + omega - 1)
            assert below['word'] == old['word']
            assert exact['word'] == first_word
            a = first_word[-1]
            entry = Q(1 << (budget + omega), 3 ** (old['length'] + 2))
            return {
                'j': j, 'budget': budget,
                'old_length': old['length'], 'old_total': old['total'],
                'next_checkpoint': p + old['length'] + 1,
                'next_valuation': a, 'positive_overshoot': omega,
                'c': omega - 1,
                'old_source_precision_bits': t + budget + 1,
                'minimal_resolving_source_precision_bits': t + budget + omega + 1,
                'additional_bits': omega, 'doubling_queries': queries,
                'entry_carry_coefficient': fraction_record(entry),
                'scope': 'Fixed-budget actual source residue; coefficient is divided by the original Gamma_p. No moving-barrier or future-guard claim.',
            }
        if extra == extra_cap:
            return {'j': j, 'budget': budget, 'resolved': False,
                    'additional_precision_cap': extra_cap,
                    'largest_queried_extra_bits': extra,
                    'doubling_queries': queries,
                    'scope': 'The crossing remains unresolved at this declared cap.'}
        extra = min(2 * extra, extra_cap)


def credit_certificate(j: int, delta: int, seed: int,
                       max_budget: int, visit_cap: int) -> dict[str, object]:
    if max_budget < delta or visit_cap < 0:
        raise ValueError('precision cap must include the initial budget and the visit cut must be nonnegative')
    current = OLD.decode_source(j, delta)
    assert 2 <= seed <= current['length'] <= delta
    target = Q(1 << (delta - seed))
    assert current['coefficient'] < target
    budget = delta
    stages: list[dict[str, object]] = []
    reason = ''
    while True:
        if current['length'] >= visit_cap:
            reason = 'declared visit cut reached'
            break
        remaining = target - current['coefficient']
        if remaining <= 0:
            reason = 'remaining credit exhausted'
            break
        candidate = floor_log2(remaining * 3 ** (current['length'] + 2))
        if candidate <= budget:
            reason = 'next safe budget does not increase'
            break
        if budget == max_budget:
            reason = 'declared finite precision cap reached'
            break
        proposed = min(candidate, max_budget)
        refined = OLD.decode_source(j, proposed)
        sharp_cost = Q(1 << proposed, 3 ** (current['length'] + 2))
        assert refined['coefficient'] - current['coefficient'] <= sharp_cost <= remaining
        assert refined['coefficient'] <= target
        stages.append({
            'old_budget': budget, 'new_budget': proposed,
            'old_length': current['length'], 'new_length': refined['length'],
            'source_precision_bits': t + proposed + 1,
            'sharp_extra_coefficient_bound': fraction_record(sharp_cost),
            'remaining_coefficient_credit_before': fraction_record(remaining),
            'exact_new_coefficient': fraction_record(refined['coefficient']),
        })
        budget, current = proposed, refined
    return {
        'j': j, 'initial_budget': delta, 'seed_h': seed,
        'declared_max_budget': max_budget, 'declared_visit_cut': visit_cap,
        'final_budget': budget, 'final_length': current['length'],
        'last_completed_checkpoint': p + current['length'],
        'final_carry_index': p + current['length'] + 1,
        'source_precision_bits': t + budget + 1,
        'exact_final_coefficient': fraction_record(current['coefficient']),
        'coefficient_credit': fraction_record(target),
        'stages': stages, 'termination': reason,
        'scope': 'Requires delta=U_p-51 for the chosen source. Certifies only completed checkpoints, with original Gamma_p retained. Does not assert full-cut success.',
    }


def constant_controls() -> dict[str, int]:
    check(3 ** 53 > 2 ** 84, 'integer_power_input')
    check(3 ** 5 < 2 ** 8, 'integer_power_input')
    for h in (0, 1, 2, 3, 37, 53, 106, 1000):
        extension = 31 * h // 53 + 1
        check(Q(1 << extension) <= 2 * Q(3, 2) ** h,
              'same_exponential_extension_constant', h)
        check(Q(2, 3) + Q(2, 9) == Q(8, 9), 'carry_constant', h)
        check(extension <= max(1, h), 'extension_horizon_integer_step', h)
    for value in (Q(1, 17), Q(1, 16), Q(1, 15), Q(3, 2),
                  Q(2), Q(5), Q(255, 2), Q(128), Q(257, 2), Q(1 << 400, 3)):
        exponent = floor_log2(value)
        lower = Q(1 << exponent) if exponent >= 0 else Q(1, 1 << (-exponent))
        check(lower <= value < 2 * lower, 'exact_credit_integer_logarithm', str(value))
    for L in (163, 487, 1459, 3501):
        up = (3 ** (L + p + 2)).bit_length() - 1 - L - 7
        delta = up - t
        d = 3 * (17 * L // 8 - p) // 4
        check(delta >= 49 and 2 * delta + 1 < d,
              'enlarged_stopping_horizon', L)
        check(Q(d - 2 * delta - 1) > Q(63 * L, 160) + Q(439, 10),
              'enlarged_stopping_horizon_margin', L)
    r = 4 + (1 << 54)
    bits = (6 * 10**16 * (r + 1)).bit_length()
    window = ((84 * r) // 53 - 6) // bits
    extension = 31 * window // 53 + 1
    check(window == 259555656054285 and extension == 151815572409111,
          'first_nonbase_uniform_integer_certificates')
    return {'r': r, 'integer_window': window, 'additional_source_bits': extension}


def fixed_cylinder_controls() -> dict[str, int]:
    records = cylinders = 0
    for budget in range(6):
        for extra in range(1, 5):
            for residue in range(1 << budget):
                old = OLD.decode_source(residue, budget)
                lengths: Counter[int] = Counter()
                prefix_ok = bounds_ok = oracle_ok = terminal_ok = True
                for lift in range(1 << extra):
                    j = residue + (lift << budget)
                    refined = OLD.decode_source(j, budget + extra)
                    prefix_ok &= refined['word'][:old['length']] == old['word']
                    added = refined['length'] - old['length']
                    difference = refined['coefficient'] - old['coefficient']
                    bounds_ok &= (0 <= difference <= refinement_bound(budget + extra, old['length'], added)
                                  <= Q(1 << (budget + extra), 3 ** (old['length'] + 2)))
                    terminal_ok &= refined['terminal_residue'] & 1 == 1
                    if added:
                        omega = sum(refined['word'][:old['length'] + 1]) - budget
                        lengths[omega] += 1
                    else:
                        lengths[extra + 1] += 1
                    x = OLD.checkpoint_residue(j, budget + extra)
                    word, coefficient, _ = integer_word(x, budget + extra)
                    oracle_ok &= word == refined['word'] and coefficient == refined['coefficient']
                    records += 1
                expected = Counter({s: 1 << (extra - s) for s in range(1, extra + 1)})
                expected[extra + 1] = 1
                check(lengths == expected, 'exact_overshoot_lifting_counts', (budget, extra, residue))
                check(prefix_ok and terminal_ok, 'nested_actual_source_cylinders', (budget, extra, residue))
                check(bounds_ok, 'sharp_refinement_bounds_on_source_cylinders', (budget, extra, residue))
                check(oracle_ok, 'independent_integer_oracle', (budget, extra, residue))
                attaining = old['word'] + (budget + extra - old['total'],)
                x = OLD.stopping_inverse(attaining, budget + extra)
                decoded = OLD.decode_residue(x, budget + extra)
                check(decoded['word'] == attaining and
                      decoded['coefficient'] - old['coefficient']
                      == Q(1 << (budget + extra), 3 ** (old['length'] + 2)),
                      'attaining_refinement_word', (budget, extra, residue))
                cylinders += 1
    return {'fixed_cylinders': cylinders, 'refined_source_records': records}


def crossing_controls() -> list[dict[str, object]]:
    records = []
    for j in (0, 1, 2, 17, 255):
        for budget in (0, 8, 32, 128):
            result = crossing_certificate(j, budget)
            check('positive_overshoot' in result, 'finite_source_crossing_resolved', (j, budget))
            omega = result['positive_overshoot']
            old = OLD.decode_source(j, budget)
            at = OLD.decode_source(j, budget + omega)
            below = OLD.decode_source(j, budget + omega - 1)
            check(below['word'] == old['word'] and at['length'] == old['length'] + 1,
                  'minimal_resolving_terminal_bit', (j, budget))
            check(result['next_valuation'] == budget + omega - old['total'],
                  'exact_overshoot_valuation_identity', (j, budget))
            entry = Q(1 << (budget + omega), 3 ** (old['length'] + 2))
            check(at['coefficient'] - old['coefficient'] == entry,
                  'original_coefficient_entry_carry', (j, budget))
            records.append(result)
    clipped = crossing_certificate(6, 0, extra_cap=3)
    check(clipped['positive_overshoot'] == 3 and clipped['doubling_queries'] == [1, 2, 3],
          'non_power_of_two_precision_cap_regression')
    unresolved_j = next(j for j in range(16) if not OLD.decode_source(j, 3)['word'])
    unresolved = crossing_certificate(unresolved_j, 0, extra_cap=3)
    check(unresolved['resolved'] is False and
          unresolved['largest_queried_extra_bits'] == 3 and
          unresolved['doubling_queries'] == [1, 2, 3],
          'declared_unresolved_precision_cap_is_queried')
    return records


def base_controls() -> dict[str, object]:
    L = 163
    N = (1 << L) - 1
    z = (3 ** (L + 2) + 13) // 128
    y, total, cofactor = z, 0, 13
    rows: list[dict[str, object]] = []
    word: list[int] = []
    first_odd_below_target = None
    for i in range(264):
        gamma = Q(3 ** (L + i + 2), 1 << (L + 7 + total))
        carry = Q((1 << L) * cofactor, 3 ** (L + i + 2))
        barrier = (3 ** (L + i + 2)).bit_length() - 1 - L - 7
        rows.append({'index': i, 'total': total, 'barrier': barrier,
                     'gamma': gamma, 'carry': carry, 'state': y})
        if y < N:
            first_odd_below_target = i
            break
        numerator = 3 * y + 1
        a = (numerator & -numerator).bit_length() - 1
        word.append(a)
        cofactor = 3 * cofactor + (1 << (total + 7))
        y = numerator >> a
        total += a
    check(tuple(word[:p]) == P, 'base_exact_retained_prefix')
    check(first_odd_below_target == 216 and rows[216]['total'] == 435 and rows[216]['barrier'] == 433,
          'base_first_odd_checkpoint_below_target')
    check(all(row['state'] >= N for row in rows[:216]) and rows[216]['state'] < N,
          'base_first_odd_checkpoint_guard_scope')
    check(all(row['total'] <= row['barrier'] for row in rows[:216]),
          'base_coefficient_guards_before_first_odd_below_target')
    first_odd_time = 1 + rows[first_odd_below_target]['total']
    shortcut_state = 2 * z
    first_shortcut_time = None
    previous_shortcut_state = None
    for clock in range(1, first_odd_time + 1):
        previous_shortcut_state = shortcut_state
        shortcut_state = (shortcut_state // 2 if shortcut_state % 2 == 0
                          else (3 * shortcut_state + 1) // 2)
        if shortcut_state < N:
            first_shortcut_time = clock
            break
    check(first_shortcut_time == 435 and shortcut_state == 2 * rows[216]['state']
          and previous_shortcut_state == 4 * rows[216]['state']
          and shortcut_state < N < previous_shortcut_state,
          'base_first_shortcut_descent_direct_replay')
    check(first_odd_time == 436 == first_shortcut_time + 1
          and shortcut_state % 2 == 0 and shortcut_state // 2 == rows[216]['state'],
          'base_shortcut_and_odd_checkpoint_clocks_distinguished')
    up = rows[p]['barrier']
    delta = up - t
    old = OLD.decode_source(0, delta)
    tau = p + old['length'] + 1
    check(up == 116 and delta == 65 and old['length'] == 37 and tau == 54,
          'base_old_stopping_point')
    crossing = crossing_certificate(0, delta)
    check(crossing['positive_overshoot'] == 1 and crossing['next_valuation'] == 2,
          'base_first_crossing_refinement')
    h = old['length']
    extension = 31 * h // 53 + 1
    enlarged = OLD.decode_source(0, delta + extension)
    tau_R = p + enlarged['length'] + 1
    gamma_p = rows[p]['gamma']
    actual_carry = rows[tau_R]['carry'] - rows[p + 1]['carry']
    check(extension == 22 and tau_R == 68 and tau_R - tau == 14,
          'base_genuine_one_stage_extension')
    check(enlarged['word'] == tuple(word[p:tau_R - 1]),
          'base_enlarged_prefix_integer_oracle')
    check(actual_carry == enlarged['coefficient'] / gamma_p < Q(8, 9 * (1 << h)),
          'base_same_exponential_carry_bound')
    check(all(rows[i]['gamma'] > Q(3 * (1 << h), 2) for i in range(tau, tau_R)),
          'base_automatic_post_stop_entry_guards')
    q = p + 247
    full_cut_budget = (3 ** (L + q + 2)).bit_length() - 1 - L - 7 - t
    credit = credit_certificate(0, delta, h, full_cut_budget, 247)
    budgets = [delta] + [stage['new_budget'] for stage in credit['stages']]
    counts = [old['length']] + [stage['new_length'] for stage in credit['stages']]
    check(budgets == [65, 89, 115, 129, 145, 159, 173, 184, 191, 193],
          'base_exact_credit_budget_sequence')
    check(counts == [37, 53, 62, 72, 81, 90, 97, 101, 103, 103],
          'base_exact_credit_count_sequence')
    check(credit['final_length'] - old['length'] == 66 and credit['final_carry_index'] == 120,
          'base_genuine_multistage_extension')
    final = OLD.decode_source(0, credit['final_budget'])
    check(final['word'] == tuple(word[p:120 - 1]) and
          final['coefficient'] / gamma_p == rows[120]['carry'] - rows[p + 1]['carry']
          < Q(1, 1 << h), 'base_credit_bound_independent_trajectory')
    check(credit['termination'] == 'next safe budget does not increase' and
          credit['stages'][-1]['old_length'] == credit['stages'][-1]['new_length'],
          'base_credit_unresolved_crossing_termination')
    check(all(rows[i]['gamma'] > Q(4, 3) for i in range(p + 1, 120)),
          'base_credit_automatic_guards')
    short_cap = credit_certificate(0, delta, h, 70, 247)
    check(short_cap['final_budget'] == 70 and short_cap['termination'] == 'declared finite precision cap reached',
          'finite_precision_cap_termination')
    short_cut = credit_certificate(0, delta, h, full_cut_budget, 50)
    check(short_cut['termination'] == 'declared visit cut reached' and short_cut['final_length'] >= 50,
          'declared_visit_cut_termination')
    rejected_cap = False
    try:
        credit_certificate(0, delta, h, delta - 1, 247)
    except ValueError:
        rejected_cap = True
    check(rejected_cap, 'credit_cap_must_include_initial_precision')
    before_odd_below_target = rows[216]['carry'] - rows[p + 1]['carry']
    check(before_odd_below_target < Q(1, 2), 'base_carry_before_first_odd_below_target')
    stops = []
    anchor = p
    while anchor < first_odd_below_target:
        barrier = rows[anchor]['barrier']
        endpoint = next(i for i in range(anchor + 1, first_odd_below_target + 1)
                        if rows[i]['total'] > barrier)
        omega = rows[endpoint]['total'] - barrier
        length = endpoint - anchor
        fp = Q(1 << (L + 7 + barrier), 3 ** (L + anchor + 2))
        check(rows[endpoint]['gamma'] == Q(3 ** length, 1 << omega) / fp,
              'base_original_scale_renewal_entry_identity', (anchor, endpoint))
        stops.append({'anchor': anchor, 'next_stop': endpoint,
                      'completed_intermediate_count': length - 1,
                      'positive_overshoot': omega,
                      'entry_slack': rows[endpoint]['barrier'] - rows[endpoint]['total'],
                      'entry_gamma': fraction_record(rows[endpoint]['gamma']),
                      'source_precision_to_resolve_entry': rows[endpoint]['total'] + 1,
                      'is_first_odd_checkpoint_below_target': endpoint == first_odd_below_target})
        anchor = endpoint
    return {
        'r': 4, 'L': L, 'U_p': up, 'delta': delta,
        'old_stop': tau, 'old_completed_count': old['length'],
        'first_crossing': crossing,
        'one_stage': {'seed_h': h, 'additional_source_bits': extension,
                      'new_stop': tau_R, 'additional_completed_checkpoints': tau_R - tau,
                      'source_precision_bits': up + extension + 1,
                      'exact_carry': fraction_record(actual_carry),
                      'uniform_bound': fraction_record(Q(8, 9 * (1 << h)))},
        'exact_credit': credit,
        'first_odd_checkpoint_below_target': {
            'checkpoint': first_odd_below_target, 'total': rows[first_odd_below_target]['total'],
            'barrier': rows[first_odd_below_target]['barrier'],
            'state': str(rows[first_odd_below_target]['state']), 'original_target': str(N),
            'checkpoint_shortcut_time_from_H_r': first_odd_time,
            'carry_through_preceding_odd_checkpoint': fraction_record(before_odd_below_target)},
        'first_shortcut_descent': {
            'shortcut_time_from_H_r': first_shortcut_time,
            'state': str(shortcut_state), 'preceding_state': str(previous_shortcut_state),
            'next_odd_checkpoint': first_odd_below_target,
            'next_odd_checkpoint_shortcut_time': first_odd_time},
        'static_barrier_stops_to_first_odd_checkpoint_below_target': stops,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--crossing-j', type=int)
    parser.add_argument('--budget', type=int, default=128)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.crossing_j is not None:
        if args.crossing_j < 0 or args.budget < 0:
            parser.error('parameter and relative budget must be nonnegative integers')
        rendered = json.dumps(crossing_certificate(args.crossing_j, args.budget), indent=2) + '\n'
        if args.output:
            args.output.write_text(rendered)
        else:
            print(rendered, end='')
        return
    constants = constant_controls()
    cylinders = fixed_cylinder_controls()
    crossings = crossing_controls()
    base = base_controls()
    dependencies = [
        HERE / 'POST_STOPPING_PRECISION.md', HERE / 'report_fragment.tex', Path(__file__).resolve(),
        OLD_PATH,
        ROOT / 'research_directions/source-carry-upper-bound-2026-12-08/precision/PRECISION_STOPPED_CARRY.md',
        ROOT / 'research_directions/source-carry-upper-bound-2026-12-08/dynamics/ACTUAL_EARLY_CARRY_UPPER_BOUND.md',
        ROOT / 'research_directions/source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md',
    ]
    for path in dependencies:
        check(b'\x0c' not in path.read_bytes(), 'source_text_controls', str(path.relative_to(ROOT)))
    receipt = {
        'status': 'passed', 'assertions': ASSERTIONS, 'categories': dict(sorted(COUNTS.items())),
        'baseline': '4a8096f4d986e6d04879616b3adec24a1005d384',
        'controls': {'uniform_integer_certificate': constants,
                     'fixed_cylinder_controls': cylinders,
                     'fixed_budget_crossing_records': crossings,
                     'actual_base': base},
        'sha256': {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in dependencies},
        'scope': [
            'Uniform claims have ordinary proofs in the note; these are targeted exact finite controls.',
            'The accessible base is replayed through its first odd checkpoint below N at clock 436; a direct shortcut replay finds the earlier first descent at clock 435.',
            'Nonbase records are fixed-budget modular prefixes, not nonbase adaptive stopping words.',
            'No nonbase linearly large precision or full source is materialized.',
            'A larger budget need not add a checkpoint; fixed-cylinder counts give no moving-horizon density inference.',
            'The exact-credit rule certifies only its completed prefix and does not assert uniform progress to q.',
        ],
    }
    destination = args.output or HERE / 'validation.json'
    destination.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': ASSERTIONS,
                      **cylinders, 'crossing_records': len(crossings),
                      'base_one_stage_added_visits': base['one_stage']['additional_completed_checkpoints'],
                      'base_credit_added_visits': base['exact_credit']['final_length'] - base['old_completed_count'],
                      'base_first_odd_checkpoint_below_target': base['first_odd_checkpoint_below_target']['checkpoint'],
                      'base_first_shortcut_descent_time': base['first_shortcut_descent']['shortcut_time_from_H_r'],
                      'receipt': str(destination.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
