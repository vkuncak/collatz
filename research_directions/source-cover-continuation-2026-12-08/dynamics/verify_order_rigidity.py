#!/usr/bin/env python3
"""Exact finite controls for order rigidity and the two-type obstruction.

The uniform logarithmic-form theorem is an imported mathematical input,
not proved by this verifier. All arithmetic below uses integers/Fractions.
"""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()


def check(condition, label):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] += 1


def sign(value):
    return (value > 0) - (value < 0)


def valuation(value):
    assert value > 0
    return (value & -value).bit_length() - 1


def word_data(word):
    total = 0
    numerator = 0
    sums = [0]
    for a in word:
        numerator = 3 * numerator + (1 << total)
        total += a
        sums.append(total)
    modulus = 1 << (total + 1)
    residue = ((1 << total) - numerator) * pow(3 ** len(word), -1, modulus)
    return sums, numerator, residue % modulus


def replay(source, word, target, label):
    states = [source]
    for a in word:
        value = 3 * states[-1] + 1
        check(valuation(value) == a, label + '_exact_valuation')
        states.append(value >> a)
    for state in states:
        check(state > target and state % 2 == 1, label + '_odd_guard')
    return states


def order_checks(states, sums, label):
    powers3 = [3 ** i for i in range(len(states))]
    for i in range(len(states)):
        for j in range(i + 1, len(states)):
            coefficient_sign = sign(powers3[j - i] - (1 << (sums[j] - sums[i])))
            check(coefficient_sign != 0, label + '_coefficient_nonzero')
            check(sign(states[j] - states[i]) == coefficient_sign,
                  label + '_pair_order')
    check(len(set(states)) == len(states), label + '_distinct')


def sign_changes(values):
    return sum(a != b for a, b in zip(values, values[1:]))


def budget_controls():
    certificates = {
        '3^5 < 2^8': 3 ** 5 < 2 ** 8,
        '2^134 > 163^15': 2 ** 134 > 163 ** 15,
        '164^15 < 2*163^15': 164 ** 15 < 2 * 163 ** 15,
    }
    for name, passed in certificates.items():
        check(passed, 'uniform_integer_certificate')
    for L in range(163, 1025):
        target = (1 << L) - 1
        n = 17 * L // 8
        check(target > L * (4 * L) ** 14, 'coarse_uniform_budget_control')
        check((3 * target) ** 10 > n ** 10 * (4 * L) ** 133,
              'exact_uniform_budget_control')
        check((L + 1) ** 15 < 2 * L ** 15, 'budget_induction_control')
    for L in range(163, 513):
        n = 17 * L // 8
        U_n = (3 ** (L + n + 2)).bit_length() - 1 - L - 7
        check(U_n < 4 * L, 'declared_total_control')
    # Without the size budget, a contracting coefficient can have equality.
    check((3 * 1 + 1) // 4 == 1 and 3 < 4, 'outside_budget_cycle_control')
    check(3 ** 10 < 2 ** 133, 'outside_budget_cycle_rejected_by_budget')
    return {'certificates': certificates, 'budget_L_range': [163, 1024],
            'declared_total_L_range': [163, 512]}


def actual_word_controls():
    L = 163
    target = (1 << L) - 1
    words = [word for d in range(1, 7) for word in product((1, 2, 3), repeat=d)]
    words += [tuple(1 + (i + shift) % 5 for i in range(d))
              for d in (8, 16, 24, 52) for shift in range(5)]
    for word in words:
        sums, numerator, residue = word_data(word)
        T = sums[-1]
        source = (1 << (L + T)) + residue
        check(residue % 2 == 1, 'synthetic_odd_source_residue')
        check((3 ** len(word) * source + numerator) % (1 << (T + 1)) == 1 << T,
              'synthetic_terminal_odd_filter')
        states = replay(source, word, target, 'synthetic')
        check((3 * target) ** 10 >= len(word) ** 10 * T ** 133,
              'synthetic_exact_budget')
        order_checks(states, sums, 'synthetic')
    return {'word_count': len(words), 'exhaustive_alphabet': [1, 2, 3],
            'exhaustive_lengths': [1, 6], 'additional_lengths': [8, 16, 24, 52],
            'additional_cyclic_shifts_per_length': 5,
            'target_L': L,
            'scope': 'Other actual source cylinders chosen large enough to retain every target guard; not prescribed residual-source witnesses.'}


def base_residual_control():
    L = 163
    target = (1 << L) - 1
    n = 17 * L // 8
    p, t = 16, 51
    expected_prefix = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
    source_numerator = 3 ** (L + 2) + 13
    check(source_numerator % 128 == 0, 'base_source_integrality')
    states = [source_numerator // 128]
    sums = [0]
    word = []
    first_failure = None
    for i in range(1, n + 1):
        raw = 3 * states[-1] + 1
        a = valuation(raw)
        new_sum = sums[-1] + a
        U_i = (3 ** (L + i + 2)).bit_length() - 1 - L - 7
        if new_sum > U_i:
            first_failure = i
            break
        word.append(a)
        sums.append(new_sum)
        states.append(raw >> a)
    check(first_failure == 216, 'base_first_barrier_failure')
    check(tuple(word[:p]) == expected_prefix and sums[p] == t,
          'base_certified_prefix')
    for state in states:
        check(state > target and state % 2 == 1, 'base_guarded_odd_state')
    check((3 * target) ** 10 > (len(states) - 1) ** 10 * (4 * L) ** 133,
          'base_exact_budget')
    order_checks(states, sums, 'base')
    keys = []
    slacks = []
    for i in range(len(states)):
        power = 3 ** (L + i + 2)
        k = power.bit_length() - 1
        delta = k - L - 7 - sums[i]
        phase_mantissa = Fraction(power, 1 << k)
        keys.append((delta, phase_mantissa))
        slacks.append(delta)
    check(sorted(range(len(states)), key=lambda i: keys[i]) ==
          sorted(range(len(states)), key=lambda i: states[i]), 'base_lexicographic_rank')
    q = p + 3 * (n - p) // 4
    selected = [i for i in range(p + 1, min(q, len(states) - 1) + 1) if slacks[i] <= 3]
    coefficient_signs = [sign(3 ** (j - i) - (1 << (sums[j] - sums[i])))
                         for i, j in zip(selected, selected[1:])]
    state_signs = [sign(states[j] - states[i]) for i, j in zip(selected, selected[1:])]
    check(coefficient_signs == state_signs, 'base_actual_return_signs')
    extrema = sum((states[selected[b]] - states[selected[b - 1]]) *
                  (states[selected[b + 1]] - states[selected[b]]) < 0
                  for b in range(1, len(selected) - 1))
    check(extrema == sign_changes(coefficient_signs), 'base_actual_selected_extrema')
    return {'r': 4, 'L': L, 'declared_n': n, 'declared_cut': q,
            'guarded_odd_steps_checked': len(word), 'guarded_checkpoints': len(states),
            'first_barrier_failure': first_failure, 'selected_shallow_indices': selected,
            'selected_return_signs': coefficient_signs, 'selected_extrema': extrema,
            'states_sha256': sha256(json.dumps(states).encode()).hexdigest(),
            'scope': 'The actual base prefix fails its barrier before the declared cut; it is not a surviving full-horizon word.'}


def two_type_controls():
    lengths = list(range(12, 129)) + [163, 255, 256, 511, 512, 1024]
    records = []
    for L in lengths:
        target = (1 << L) - 1
        h = L // 4
        sums = [(3 ** i).bit_length() - 1 for i in range(h + 1)]
        word = tuple(b - a for a, b in zip(sums, sums[1:]))
        actual_sums, numerator, residue = word_data(word)
        check(actual_sums == sums, 'mechanical_cumulative_profile')
        check(sums[-1] + 1 <= L, 'mechanical_modulus_fits')
        source = (1 << L) + residue
        check(1 << L <= source < 1 << (L + 1), 'mechanical_source_interval')
        states = replay(source, word, target, 'mechanical')
        for state in states:
            check(state < 5 * target, 'mechanical_near_target_upper_guard')
        for i in range(1, h + 1):
            check(1 << sums[i] < 3 ** i < 1 << (sums[i] + 1),
                  'mechanical_bounded_coefficient')
        check((1 << (L - sums[-1])) * 3 > 2 * h, 'mechanical_elementary_rank_margin')
        order_checks(states, sums, 'mechanical')
        check(set(word[1:]) == {1, 2}, 'mechanical_exactly_two_return_types')
        check(all((a, b) != (1, 1) for a, b in zip(word, word[1:])),
              'mechanical_isolated_ones')
        ones = word.count(1)
        check(ones == 2 * h - sums[-1], 'mechanical_one_count')
        return_signs = [sign(states[i + 1] - states[i]) for i in range(1, h)]
        check(return_signs == [1 if a == 1 else -1 for a in word[1:]],
              'mechanical_actual_directions')
        turns = sign_changes(return_signs)
        exact_turns = 2 * ones - 2 - int(word[-1] == 1)
        check(turns == exact_turns, 'mechanical_exact_turn_count')
        # Exact rational weakening using kappa<8/5: turns > 4h/5-3.
        check(5 * turns > 4 * h - 15, 'mechanical_linear_turn_lower_bound')
        if L in (12, 64, 128, 163, 256, 512, 1024):
            records.append({'L': L, 'h': h, 'total': sums[-1],
                            'one_count': ones, 'selected_turns': turns,
                            'return_types': [1, 2]})
    return {'tested_L': lengths, 'selected_records': records,
            'scope': 'Substitute sources above the same numerical Mersenne target; no residual-source, critical-total, full-horizon, or terminal-band claim.'}


def main():
    budget = budget_controls()
    synthetic = actual_word_controls()
    base = base_residual_control()
    counterfamily = two_type_controls()
    source_names = [
        'research_directions/source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md',
        'research_directions/source-cover-continuation-2026-12-08/dynamics/verify_order_rigidity.py',
        'research_report/sections/arithmetic_approximation.tex',
        'research_directions/first-passage-offsets/DRIFT.md',
        'research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md',
        'research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md',
        'research_directions/occupation-and-switch-extensions-2026-12-08/GENERIC_OCCUPATION_OBSTRUCTION.md',
    ]
    receipt = {
        'status': 'passed', 'date': '2026-12-08',
        'baseline_commit': '2276b243f2dfa5555e2abce3d4abfb1e8b108393',
        'assertions': sum(COUNTS.values()), 'assertions_by_category': dict(sorted(COUNTS.items())),
        'integer_budget': budget, 'actual_word_controls': synthetic,
        'base_residual_control': base, 'two_type_controls': counterfamily,
        'source_sha256': {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in source_names},
        'limitations': [
            'The uniform Rhin inequality is an inherited published theorem input; it is not verified by these finite assertions.',
            'Only the actual r=4 prefix is directly replayed among the prescribed residual sources.',
            'The synthetic and mechanical controls use substitute sources and do not certify actual full-horizon survivors.',
            'No actual qualifying cap-cover theorem, contrary occupation upper bound, historical suite replay, or Lean build is claimed.',
        ],
    }
    output = HERE / 'order_receipt.json'
    output.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': receipt['assertions'],
                      'actual_words': synthetic['word_count'],
                      'base_guarded_steps': base['guarded_odd_steps_checked'],
                      'counterfamily_lengths': len(counterfamily['tested_L']),
                      'receipt': output.relative_to(ROOT).as_posix()}))


if __name__ == '__main__':
    main()
