#!/usr/bin/env python3
"""Exact controls for phase reset/source-height bounds, not a Collatz proof."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path


COUNTS = Counter()


def check(condition, label):
    assert condition, label
    COUNTS[label] += 1


def v2(value):
    value = Fraction(value)
    assert value
    num, den = abs(value.numerator), value.denominator
    return (num & -num).bit_length() - (den & -den).bit_length()


def odd_step(y):
    assert isinstance(y, int) and y > 0 and y % 2
    value = 3 * y + 1
    a = v2(value)
    return value >> a, a


def actual_path(y, length):
    states, valuations = [y], []
    for _ in range(length):
        y, a = odd_step(y)
        states.append(y)
        valuations.append(a)
    return states, valuations


def defect(c, cp, a):
    return 1 + (1 << a) * cp - 3 * c


def best_labels(valuations, centers):
    """Minimum defect count, retaining a witness label sequence at each prefix."""
    states = {c: (0, [c]) for c in centers}
    prefixes = [min(states.values(), key=lambda row: row[0])]
    for a in valuations:
        updated = {}
        for cp in centers:
            updated[cp] = min(
                ((cost + int(defect(c, cp, a) != 0), path + [cp])
                 for c, (cost, path) in states.items()),
                key=lambda row: row[0],
            )
        states = updated
        prefixes.append(min(states.values(), key=lambda row: row[0]))
    return prefixes


def verify_labelled_path(states, vals, labels):
    n = len(vals)
    assert len(states) == len(labels) == n + 1
    u_max = max(c.numerator for c in labels)
    # Using only labels present makes this at least as strong as using a larger dictionary.
    h0 = (u_max * (states[0] + 1)).bit_length() - 1
    q = sum(defect(labels[i], labels[i + 1], a) != 0 for i, a in enumerate(vals))
    check(n + 1 <= h0 * ((1 << (q + 1)) - 1), 'integer_source_height_bound')
    run_start = 0
    for i, a in enumerate(vals):
        c, cp = labels[i], labels[i + 1]
        z = c.denominator * states[i] + c.numerator
        zp = cp.denominator * states[i + 1] + cp.numerator
        check(z > 0 and z % 2 == 0 and zp > 0 and zp % 2 == 0,
              'positive_even_shifted_numerators')
        check(v2(z) <= h0 + i, 'entry_height_bound')
        check(2 * (states[i + 1] + 1) <= 3 * (states[i] + 1),
              'actual_height_growth')
        if defect(c, cp, a) == 0:
            check((1 << a) * c.denominator * zp == 3 * cp.denominator * z,
                  'zero_phase_transport')
            check(v2(zp) == v2(z) - a, 'zero_phase_precision')
        else:
            c0 = labels[run_start]
            e0 = v2(c0.denominator * states[run_start] + c0.numerator)
            total = sum(vals[run_start:i])
            check(i - run_start <= total <= e0 - 1, 'zero_run_budget')
            check(i + 1 <= 2 * run_start + h0, 'integer_reset_recursion')
            run_start = i + 1
    c0 = labels[run_start]
    e0 = v2(c0.denominator * states[run_start] + c0.numerator)
    check(n - run_start <= sum(vals[run_start:]) <= e0 - 1,
          'terminal_zero_run_budget')
    return {'states': n + 1, 'nonzero_edges': q, 'height_floor': h0}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path, default=Path.cwd())
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('reset_budget_receipt.json'))
    args = parser.parse_args()
    dictionaries = [
        [Fraction(1)],
        [Fraction(5), Fraction(7)],
        [Fraction(19, 11), Fraction(23, 11), Fraction(29, 11)],
        [Fraction(1), Fraction(5), Fraction(7), Fraction(19, 11),
         Fraction(23, 11), Fraction(29, 11)],
    ]
    centers = dictionaries[-1]
    reset_cases = Counter()
    for y in range(1, 512, 2):
        for c, cp in itertools.permutations(centers, 2):
            e, h, ep = v2(y + c), v2(cp - c), v2(y + cp)
            if e < h:
                check(ep == e, 'nonresonant_unchanged')
                reset_cases['unchanged'] += 1
            elif e > h:
                check(ep == h, 'nonresonant_loss')
                reset_cases['loss'] += 1
            else:
                check(ep > h, 'resonant_gain')
                check(ep == h + v2((y + c) / (1 << h) + (cp - c) / (1 << h)),
                      'exact_reset_depth')
                reset_cases['gain'] += 1

    prefix_count = 0
    sample_27 = []
    for source in range(1, 256, 2):
        states, vals = actual_path(source, 24)
        for dictionary in dictionaries:
            best = best_labels(vals, dictionary)
            for n, (q, labels) in enumerate(best):
                row = verify_labelled_path(states[:n + 1], vals[:n], labels)
                check(row['nonzero_edges'] == q, 'selected_defect_count')
                prefix_count += 1
            if source == 27:
                sample_27.append({
                    'dictionary': [str(c) for c in dictionary],
                    **verify_labelled_path(states, vals, best[-1][1]),
                })

    # Independent enumeration verifies the optimizing label choice in small cases.
    brute_paths = 0
    dictionary = dictionaries[1]
    for source in range(1, 32, 2):
        states, vals = actual_path(source, 6)
        optimum = len(vals)
        for labels in itertools.product(dictionary, repeat=7):
            q = sum(defect(labels[i], labels[i + 1], a) != 0
                    for i, a in enumerate(vals))
            optimum = min(optimum, q)
            verify_labelled_path(states, vals, labels)
            brute_paths += 1
        check(optimum == best_labels(vals, dictionary)[-1][0],
              'independent_label_enumeration')

    shadow_rows = []
    for k in range(1, 41):
        source = (1 << (3 * k + 1)) - 5
        states, vals = actual_path(source, 2 * k + 1)
        check(vals[:2 * k] == [1, 2] * k, 'original_shadow_valuations')
        check(vals[-1] == 3, 'original_shadow_exit')
        labels = [Fraction(5 if i % 2 == 0 else 7) for i in range(2 * k + 1)]
        row = verify_labelled_path(states[:2 * k + 1], vals[:2 * k], labels)
        check(row['nonzero_edges'] == 0, 'original_shadow_zero_edges')
        check(sum(vals[:2 * k]) == v2(source + 5) - 1, 'original_shadow_sharp_precision')
        shadow_rows.append({'k': k, **row})

    new_rows = []
    for k in range(33):
        source = ((1 << (6 * k + 5)) - 11) // 3
        check(3 * source == (1 << (6 * k + 5)) - 11, 'reset_source_integrality')
        check(source == int('10' * (3 * k) + '0111', 2), 'reset_source_binary_pattern')
        check(v2(source + 1) == 3, 'fixed_initial_precision')
        count = 2 * k + 1
        states, vals = actual_path(source, 2 * count + 2)
        check(vals[:1 + 2 * count] == [1] + [1, 2] * count, 'reset_actual_valuations')
        check(vals[-1] == 3, 'reset_shadow_exit')
        check(states[1] == (1 << (6 * k + 4)) - 5, 'reset_enters_original_family')
        check(v2(states[1] + 1) == 2, 'reset_incoming_precision')
        check(v2(states[1] + 5) == 6 * k + 4, 'reset_outgoing_precision')
        check(sum(vals[:-1]) == 3 + (6 * k + 2) - 1, 'exact_cumulative_reset_budget')
        labels = [Fraction(1)] + [Fraction(5 if i % 2 == 0 else 7)
                                   for i in range(2 * count + 1)]
        row = verify_labelled_path(states[:-1], vals[:-1], labels)
        check(row['nonzero_edges'] == 1, 'reset_single_nonzero_phase_edge')
        check(min(states[:-1]) >= source, 'reset_odd_prefix_survival')
        for y, a in zip(states[:-2], vals[:-1]):
            value = 3 * y + 1
            for j in range(1, a + 1):
                check((value >> j) >= source, 'reset_shortcut_prefix_survival')
        if k in [0, 1, 2, 8, 32]:
            new_rows.append({'k': k, 'source': str(source), 'source_binary': bin(source)[2:],
                             'first_state': str(states[1]),
                             'initial_center_1_precision': 3,
                             'reset_center_5_precision': 6 * k + 4, **row})

    witness = args.repo / 'research_directions/trajectory-bridges/comparative_trace_receipt.json'
    stored = json.loads(witness.read_text())
    formal_word = [a for a, multiplicity in stored['formal']['valuation_word_rle']
                   for _ in range(multiplicity)]
    x = Fraction(int(stored['source']['normalized_source_z']))
    admitted = []
    for j, a in enumerate([None] + formal_word):
        if j:
            x = (3 * x + 1) / (1 << a)
        admitted.append(x.denominator == 1 and x.numerator > 0 and x.numerator % 2 == 1)
        if j == 17:
            check(x.denominator == 1 and x.numerator % 2 == 0, 'J71_even_checkpoint')
        if j == 18:
            check(x.denominator == 2, 'J71_first_fraction_checkpoint')
    check(all(admitted[:17]) and not any(admitted[17:]), 'J71_actualness_boundary')
    check(x.denominator == 1 << 587, 'J71_persistent_denominator')

    result = {
        'status': 'passed',
        'scope': 'Exact finite controls for existing resonance identities, an explicit reset family, and the integer source-height/phase-defect bound. No ESS theorem, universal residual descent, or Collatz conclusion is inferred from these checks.',
        'driver_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'arithmetic': 'Integer and Fraction only; no floating-point logarithmic certification.',
        'reset_law': {'odd_states': 256, 'ordered_center_pairs': 30, 'cases': dict(reset_cases)},
        'source_height_controls': {'odd_sources': 128, 'transitions_per_source': 24,
                                   'dictionaries': [[str(c) for c in d] for d in dictionaries],
                                   'optimized_prefixes': prefix_count,
                                   'independently_enumerated_label_paths': brute_paths,
                                   'source_27_examples': sample_27},
        'original_shadow_family': {'k_min': 1, 'k_max': 40,
                                   'all_phase_defects_zero': True,
                                   'all_zero_run_precision_budgets_sharp': True},
        'reset_family': {'k_min': 0, 'k_max': 32, 'selected_examples': new_rows,
                         'entire_family_termination_claimed': False,
                         'prime_support_fixed_across_parameters': False},
        'J71_guard': {'input_receipt_sha256': hashlib.sha256(witness.read_bytes()).hexdigest(),
                      'last_admitted_odd_checkpoint': 16, 'first_even_checkpoint': 17,
                      'first_nonintegral_checkpoint': 18},
        'counts': dict(sorted(COUNTS.items())),
        'total_checks': sum(COUNTS.values()),
        'limits': ['Counts overlap and are not distinct mathematical inputs.',
                   'Real logarithmic bound is certified by its written proof, not floating point.',
                   'No new general resonance theorem or literature priority is claimed.',
                   'The actual-prefix bound alone does not assume or prove distinctness.',
                   'An ESS bound on distinct exceptional transitions needs distinct states and fixed C,S.'],
    }
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'total_checks': result['total_checks'],
                      'optimized_prefixes': prefix_count, 'output': str(args.output)}, indent=2))


if __name__ == '__main__':
    main()
