#!/usr/bin/env python3
"""Focused independent controls for the guarded full-prefix gcd lemma.

This does not import or replay the authored strategy checker. Free phases
and arbitrary integer lattice examples are distinguished from the actual
base-source prefix, whose first guard failure is explicitly retained.
"""
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if not value:
        raise ValueError('zero has no finite dyadic valuation')
    value = abs(value)
    return (value & -value).bit_length() - 1


def odd(value):
    return abs(value) >> v2(value) if value else 0


def target(word):
    partial = [0]
    for value in word:
        partial.append(partial[-1] + value)
    numerator = sum(3 ** (len(word) - index - 1) * (1 << partial[index])
                    for index in range(len(word)))
    return 3 ** len(word) + numerator - (1 << partial[-1])


def profile(slack, phase_power, word):
    values = [F(1 << slack) * phase_power]
    for valuation in word:
        values.append(values[-1] * F(3, 1 << valuation))
    return values


def window_and_boundary_controls():
    for slack, length, total, max_departure, odd_bound in (
            (9, 25, 49, 11, 511), (6, 17, 33, 8, 63)):
        ceiling = total - slack
        check(1 << (ceiling - 1) < 3 ** length < 1 << ceiling,
              'exact_uniform_barrier_increment_ceiling')
        check(total == slack + ceiling < 2 * length,
              'guard_budget_forces_a_valuation_one')
        check(max_departure == slack + 2
              and odd(4 - (1 << max_departure)) == odd_bound,
              'first_departure_and_single_endpoint_odd_bounds')
        phase_power = F(127, 64)
        neutral = (2,) * (length - 1)
        check(all(value >= 1 for value in profile(slack, phase_power, neutral))
              and profile(slack, phase_power, neutral + (2,))[-1] < 1,
              'full_window_guard_is_necessary_free_phase_control')
        word = neutral + (1,)
        check(sum(word) == total
              and all(value >= 1 for value in profile(slack, phase_power, word)),
              'guarded_free_phase_window_attains_total')
        check(target(word) == 1 << total,
              'guarded_free_phase_window_attains_dyadic_gcd_exponent')
        check(profile(slack, phase_power, (max_departure,))[-1] >= 1
              and profile(slack, phase_power, (max_departure + 1,))[-1] < 1,
              'single_departure_guard_boundary_is_sharp')
        # The incoming phase here is freely chosen, not a prescribed-source phase.
        p, q = 16, 263
        arbitrary = [a for a in range(p, q + 1) if a + length > q]
        completed = [a for a in range(p, q) if a + length > q]
        check(len(arbitrary) == length and q in arbitrary,
              'terminal_arbitrary_anchor_count_includes_q')
        check(len(completed) == length - 1 and q not in completed,
              'terminal_completed_anchor_count_excludes_q')
    slope = 23644743928389883
    check(49 <= 55 and 33 <= 55 and slope % (1 << 16) == 8443,
          'full_inverse_slope_precision_is_available')
    check(slope % (1 << 49) != 8443 and slope % (1 << 33) != 8443,
          'small_slope_residue_cannot_be_reused_at_window_precision')


def selected_full_prefix_controls():
    words = ((2,), (2, 2, 2), (1,), (5, 1), (2, 3, 1),
             (4, 6, 2), (5, 8, 2), (3, 5), (2, 2, 4, 2, 1, 7, 2))
    for word in words:
        targets = [target(word[:index]) for index in range(1, len(word) + 1)]
        state, total, previous = F(1), 0, 0
        increments = []
        for value, signed_target in zip(word, targets):
            increments.append((1 << total) * (4 - (1 << value)))
            state = (3 * state + 1) / (1 << value)
            total += value
            check(signed_target == (1 << total) * (state - 1),
                  'independent_rational_endpoint_target')
            check(signed_target - 3 * previous == increments[-1],
                  'prefix_triangular_difference')
            previous = signed_target
        divisor = reduce(gcd, targets, 0)
        check(divisor == reduce(gcd, increments, 0),
              'full_prefix_gcd_equals_increment_gcd')
        check(odd(divisor) == reduce(gcd, (odd(4 - (1 << a)) for a in word), 0),
              'full_prefix_odd_gcd_formula')
        if all(value == 2 for value in word):
            check(divisor == 0, 'neutral_rank_one_exception')
            continue
        departure = next(i for i, value in enumerate(word) if value != 2)
        nu = 2 * departure + (1 if word[departure] == 1 else 2)
        check(all(v2(value) == nu for value in targets if value),
              'all_later_prefixes_retain_first_departure_precision')
        if 1 in word:
            first_one = word.index(1)
            check(all(reduce(gcd, targets[:index], 0) == 1 << nu
                      for index in range(first_one + 1, len(word) + 1)),
                  'lattice_stabilizes_after_first_valuation_one')
        else:
            exponent_gcd = reduce(gcd, (a - 2 for a in word if a != 2), 0)
            check(odd(divisor) == (1 << exponent_gcd) - 1,
                  'no_one_exponent_gcd_classification')
    check(odd(gcd(target((3,)), target((3, 5)))) == 1,
          'valuation_one_is_sufficient_not_necessary')


def essential_hypothesis_controls():
    first, final = target((5,)), target((5, 1))
    check((first, final) == (-28, -20) and gcd(first, final) == 4,
          'sparse_endpoint_countercontrol_full_prefix_values')
    check(odd(final) == 5 and odd(gcd(first, final)) == 1,
          'including_only_the_endpoint_with_valuation_one_is_insufficient')
    check(odd(first) == 7,
          'first_nonneutral_endpoint_need_not_remove_odd_divisors')
    scale, incoming = 128, 13
    rows = ((1, incoming), (3, 3 * incoming + 2 * scale),
            (9, 9 * incoming + 10 * scale))
    lambdas = (3, 1, 1)
    A = sum(c * row[0] for c, row in zip(lambdas, rows))
    D = sum(c * row[1] for c, row in zip(lambdas, rows))
    z = lambdas[1] + 5 * lambdas[2]
    check(reduce(gcd, lambdas, 0) == 1 and (A, z, gcd(A, D)) == (15, 6, 3),
          'primitive_row_coefficients_are_not_primitive_lattice_coordinates')
    check(gcd(A // 3, z // 3) == 1 and gcd(A // 3, D // 3) == 1,
          'primitive_odd_lattice_coordinates_have_no_common_divisor')
    minors = [abs(rows[i][0] * rows[j][1] - rows[j][0] * rows[i][1])
              for i in range(3) for j in range(i + 1, 3)]
    check(reduce(gcd, minors, 0) == scale * 2,
          'full_row_lattice_determinant_includes_incoming_row')
    omitted_determinant = abs(rows[1][0] * rows[2][1] - rows[2][0] * rows[1][1])
    check(omitted_determinant == 6 * scale * 2
          and gcd(rows[1][0], rows[2][0]) == 3,
          'omitting_incoming_row_changes_the_integer_lattice')
    # This is an arbitrary integer lattice control, not a source checkpoint.
    check(gcd(3, 3 * incoming + scale * 2 * 3) == 3,
          'odd_A_alone_does_not_imply_a_primitive_combination')


def actual_base_prefix_controls():
    L = 163
    check((3 ** (L + 2) + 13) % 128 == 0,
          'exact_base_source_division')
    ys = [(3 ** (L + 2) + 13) // 128]
    totals, cofactors, word = [0], [13], []
    for index in range(216):
        numerator = 3 * ys[-1] + 1
        valuation = v2(numerator)
        word.append(valuation)
        cofactors.append(3 * cofactors[-1] + (1 << (totals[-1] + 7)))
        totals.append(totals[-1] + valuation)
        ys.append(numerator >> valuation)
    barriers = [(3 ** (L + i + 2)).bit_length() - 1 - L - 7
                for i in range(len(ys))]
    check(all((1 << (S + 7)) * y == 3 ** (L + i + 2) + C
              for i, (y, S, C) in enumerate(zip(ys, totals, cofactors))),
          'actual_base_cofactor_identity_retains_entire_prefix')
    check(word[:16] == [4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1]
          and totals[16] == 51, 'actual_protected_prefix')
    check(all(totals[i] <= barriers[i] for i in range(216))
          and totals[216] > barriers[216],
          'actual_guarded_prefix_ends_at_215')
    actual_examples = []
    q = 16 + (3 * ((17 * L) // 8 - 16)) // 4
    for anchor in (207, 209, 212):
        values = word[anchor:215]
        targets = [target(values[:i]) for i in range(1, len(values) + 1)]
        first_one = values.index(1) + 1
        departure = next(i for i, value in enumerate(values) if value != 2)
        nu = 2 * departure + (1 if values[departure] == 1 else 2)
        scale = 1 << (totals[anchor] + 7)
        incoming = cofactors[anchor] - scale
        shifted = [cofactors[b] - (1 << (totals[b] + 7))
                   for b in range(anchor + 1, 216)]
        check(0 <= barriers[anchor] - totals[anchor] <= 6,
              'actual_shallow_anchor_with_observed_first_one')
        check(all(M == 3 ** (i + 1) * incoming + scale * T
                  for i, (M, T) in enumerate(zip(shifted, targets))),
              'actual_complete_prefix_rows_match_original_cofactors')
        check(all(reduce(gcd, targets[:i], 0) == 1 << nu
                  for i in range(first_one, len(values) + 1)),
              'actual_full_prefix_gcd_stabilization')
        check(ys[anchor] % 2 == 1 and v2(ys[anchor] - 1) == nu,
              'actual_terminal_oddness_matches_first_departure')
        check(all(totals[b + 1] + 8 > totals[b] + 8
                  for b in range(anchor + first_one, 215)),
              'dyadic_endpoint_precision_keeps_growing_after_lattice_stabilizes')
        check(anchor < 216 <= anchor + 17 <= q,
              'actual_example_does_not_have_the_full_17_step_guarded_window')
        actual_examples.append({'anchor': anchor, 'observed_end': 215,
                                'slack': barriers[anchor] - totals[anchor],
                                'first_one_offset': first_one, 'gcd': 1 << nu,
                                'full_window_guards_asserted': False})
    DETAILS['actual_base_examples'] = actual_examples


def main():
    window_and_boundary_controls()
    selected_full_prefix_controls()
    essential_hypothesis_controls()
    actual_base_prefix_controls()
    receipt = {
        'status': 'passed', 'reviewer': 'parallel_dynamics_workstream',
        'assertions': sum(COUNTS.values()), 'categories': dict(sorted(COUNTS.items())),
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'details': DETAILS,
        'scope': [
            'Focused independent controls accompany ordinary review of the uniform proof.',
            'No imports or reruns of the authored strategy checker; these review counts are separate.',
            'Free-phase and arbitrary lattice controls do not claim prescribed-source status.',
            'Actual base controls stop at the first guard failure at index 216 and assert no future guard.',
            'No source occupation theorem, reduced-height bound, full nonbase source, Lean replay or external peer review.'
        ]
    }
    (HERE / 'strategy_controls.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': receipt['status'], 'assertions': receipt['assertions']}, sort_keys=True))


if __name__ == '__main__':
    main()
