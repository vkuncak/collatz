#!/usr/bin/env python3
"""Independent exact controls of the lattice and root selection interface."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if not value:
        raise ValueError('zero has no finite valuation')
    value = abs(value)
    return (value & -value).bit_length() - 1


def index(rows):
    return reduce(gcd, (a * d - b * c for (a, b), (c, d)
                        in combinations(rows, 2)), 0)


def word_rows(word, incoming_total, incoming_shifted):
    # Closed ordered-affine sums, independent of the canonical shifted loop.
    totals = [incoming_total]
    for letter in word:
        totals.append(totals[-1] + letter)
    initial_scale = 1 << (incoming_total + 7)
    initial_cofactor = incoming_shifted + initial_scale
    rows, numerators = [], []
    for length in range(len(word) + 1):
        numerator = sum(3 ** (length - 1 - j)
                        * (1 << (totals[j] - incoming_total)) for j in range(length))
        numerators.append(numerator)
        cofactor = 3 ** length * initial_cofactor + initial_scale * numerator
        rows.append((3 ** length, cofactor - (1 << (totals[length] + 7))))
    precisions = [total + 8 for total in totals]
    relative_total = totals[-1] - incoming_total
    word_modulus = 1 << (relative_total + 1)
    start = ((1 << relative_total) - numerators[-1]) * pow(3 ** len(word), -1, word_modulus) % word_modulus
    start += word_modulus
    source_representative = initial_scale * start - initial_cofactor
    state = start
    for letter in word:
        numerator = 3 * state + 1
        check(v2(numerator) == letter, 'ordinary_word_realization_from_complete_residue')
        state = numerator >> letter
    for row, precision in zip(rows, precisions):
        check((row[0] * source_representative + row[1]) % (1 << precision) == 0,
              'closed_affine_rows_have_compatible_terminal_oddness')
    return rows, precisions, source_representative


def scaled_rows(rows, precisions, target):
    return [(a << max(0, target - precision), d << max(0, target - precision))
            for (a, d), precision in zip(rows, precisions)]


def lattice_controls():
    words = ((1,), (1, 2), (2, 1), (3, 1), (4, 2, 1),
             (2, 2, 1), (1, 2, 2), (2, 3, 1, 1, 1))
    precision_instances = 0
    for number, word in enumerate(words):
        rows, precisions, residue = word_rows(word, number % 3, -17 if number % 2 else 73)
        first_one = word.index(1)
        selected = sorted({0, first_one, first_one + 1, len(word)})
        for target in range(precisions[first_one], precisions[-1] + 1):
            precision_instances += 1
            modulus = 1 << target
            weighted = scaled_rows(rows, precisions, target)
            check(index(weighted) == modulus, 'full_weighted_lattice_index_by_all_minors')
            check(index([weighted[i] for i in selected]) == modulus,
                  'four_selected_rows_have_the_full_index')
            check(gcd(weighted[0][0], weighted[-1][0]) == 1,
                  'incoming_and_final_first_coordinates_are_coprime')
            factor = 1 if target == precisions[first_one] else 2
            vertical = tuple(factor * weighted[first_one + 1][coordinate]
                             - 3 * weighted[first_one][coordinate] for coordinate in (0, 1))
            check(vertical == (0, modulus), 'valuation_one_vertical_generator_at_both_boundaries')
            pairs = ((1, -residue), (3, -3 * residue + modulus),
                     (0, modulus), (2, -2 * residue + modulus // 2), (1, 0))
            for pair in pairs:
                in_span = index(weighted + [pair]) == modulus
                in_congruence = (pair[1] + residue * pair[0]) % modulus == 0
                check(in_span == in_congruence,
                      'independent_augmented_minor_membership_matches_congruence')
            odd_multiple = (3, 3 * (-residue + modulus))
            reduced_odd = (1, -residue + modulus)
            check(index(weighted + [odd_multiple]) == index(weighted + [reduced_odd]) == modulus,
                  'odd_common_factor_reduction_preserves_membership')
            even_pair = (2, -2 * residue + modulus)
            reduced_even = (1, -residue + modulus // 2)
            check(index(weighted + [even_pair]) == modulus
                  and index(weighted + [reduced_even]) < modulus,
                  'even_reduction_really_loses_one_precision_bit')
    DETAILS['lattice'] = {
        'words': [list(word) for word in words],
        'all_admissible_precision_instances': precision_instances,
        'scope': 'Ordinary short words and closed affine rows with arbitrary incoming odd cofactors, including negative shifted values; no prescribed-source or guarded-window claim.',
    }


def hypothesis_controls():
    for word, extra in (((3,), 1), ((2, 1), 2)):
        rows, precisions, _ = word_rows(word, 0, 73)
        weighted = scaled_rows(rows, precisions, precisions[0])
        check(index(weighted) == 1 << (precisions[0] + extra),
              'missing_or_too_late_valuation_one_changes_index')
    rows, precisions, residue = word_rows((2, 2), 0, 73)
    check(index(scaled_rows(rows, precisions, precisions[-1])) == 0,
          'all_neutral_rows_have_rank_one')
    rows, precisions, residue = word_rows((2, 1), 0, 73)
    target = precisions[1]
    weighted = scaled_rows(rows, precisions, target)
    check(index([weighted[0], weighted[-1]]) == 1 << (target + 2),
          'sparse_endpoints_can_omit_required_vertical_generator')
    too_high = scaled_rows(rows, precisions, precisions[-1] + 1)
    check(all(row[0] % 2 == 0 for row in too_high),
          'above_last_precision_excludes_every_odd_first_coordinate')


def eligibility_and_certificate_controls():
    weight, constant = 100304, 1672036692832000
    check(25 * weight == 2507600 < 2100 * 1195 == 2509500,
          'eligible_anchor_threshold_1195')
    check(25 * weight > 2100 * 1194,
          'threshold_1194_does_not_follow_from_count_only')
    lower = 2100 * 658614 // weight + 1 - 25
    check(lower == 13764, 'eligible_anchor_count_at_ledger_threshold')
    for m in (1, 32, 1194, 1195, 100304, 658614):
        q = 16 + 3 * m // 4
        terminal = [a for a in range(16, q + 1) if a > q - 25]
        check(len(terminal) <= 25 and terminal[-1] == q,
              'ineligible_anchor_positions_include_final_cut')
        count = 2100 * m // weight + 1
        check((count - 1) * weight <= 2100 * m < count * weight,
              'strict_weight_violation_uses_floor_plus_one')
        if q - 25 >= 16:
            check((q - 25) + 25 == q,
                  'eligible_equality_boundary_needs_no_guard_after_cut')
    check(3 ** 25 < 1 << 40 and 9 + 40 < 2 * 25,
          'eligible_guarded_window_contains_a_valuation_one')

    # Only exponent and horizon inequalities are checked for these r values.
    # They are not materialized prescribed nonbase trajectories.
    for r in (4, 8, 64):
        L = 2 * 3 ** r + 1
        n = 17 * L // 8
        q = 16 + 3 * (n - 16) // 4
        check(L + q + 2 < 3 ** (r + 2),
              'direct_pair_source_exponent_majorant')
        check(Fraction(1297 * L, 328) + Fraction(171, 41) < 4 * L,
              'explicit_capped_precision_is_below_four_L')
        check(4 * L < constant * (L + 1) * (r + 2),
              'zero_case_height_exceeds_capped_precision_threshold')
    L, r = 163, 4
    q = 16 + 3 * (17 * L // 8 - 16) // 4
    guard_cap = (3 ** (L + q + 2)).bit_length() - 1 - L + 1
    for anchor in (16, 207, q):
        exponent = L + anchor + 2
        power = 3 ** exponent
        for multiple in (1, -3, 5):
            pair = (multiple, -multiple * power)
            common = gcd(*pair)
            height = max(2, abs(pair[0] // common).bit_length(), abs(pair[1] // common).bit_length())
            check(pair[0] * power + pair[1] == 0 and height > exponent >= L,
                  'direct_pair_zero_expression_has_large_reduced_height')
            check(guard_cap < 4 * L < constant * height * (r + 2),
                  'direct_pair_zero_case_uses_explicit_precision_cap')
    for r, height in ((4, 2), (4, 7), (64, 2)):
        for remainder in (0, 1, constant * (r + 2) - 1):
            precision = constant * (r + 2) * height + remainder
            allowed = precision // (constant * (r + 2))
            check(allowed == height and precision >= constant * allowed * (r + 2),
                  'strict_bit_box_and_floor_target_imply_rejection_threshold')
    DETAILS['selection_scope'] = (
        'Exact combinatorial boundary and symbolic horizon controls. The finite zero-pair examples use prescribed base exponents, but do not assert the actual base trajectory is guarded through q. The explicit guard cap is tested as an algebraic hypothesis. No uniform Yu theorem or certificate-existence implication is tested numerically.')


def main():
    lattice_controls()
    hypothesis_controls()
    eligibility_and_certificate_controls()
    receipt = {
        'status': 'passed', 'assertions': sum(COUNTS.values()),
        'categories': dict(sorted(COUNTS.items())), 'details': DETAILS,
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': [
            'Independent exact controls of the precision-weighted lattice, essential boundary hypotheses, and root eligibility/direct-pair interface.',
            'Lattice membership is independently tested by augmented two-row minors, using closed affine sums for the rows.',
            'The separate geometry reviewer owns the broad geometry controls; they are not included in this count.',
            'No heavy-charge height selection, source occupation bound, nonbase full trajectory, frozen-suite replay, Lean proof, or external peer review is asserted.',
        ],
    }
    (HERE / 'global_controls.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'independent_assertions': receipt['assertions']}, sort_keys=True))


if __name__ == '__main__':
    main()
