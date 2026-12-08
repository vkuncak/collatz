#!/usr/bin/env python3
"""Focused independent controls of precision-preserving row generation.

Local data are built from the unshifted cofactor recurrence, and the
unit generator uses a modular inverse rather than the authored Bezout
implementation. Arbitrary local words are not prescribed-source claims.
"""
from collections import Counter
from functools import reduce
from hashlib import sha256
from itertools import combinations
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
        raise ValueError('zero has no finite valuation')
    value = abs(value)
    return (value & -value).bit_length() - 1


def dot_rows(coefficients, rows):
    return tuple(sum(c * row[j] for c, row in zip(coefficients, rows)) for j in (0, 1))


def determinant_index(rows):
    return reduce(gcd, (a[0] * b[1] - a[1] * b[0]
                        for a, b in combinations(rows, 2)), 0)


def local_data(word, incoming_sum, incoming_cofactor):
    sums, cofactors = [incoming_sum], [incoming_cofactor]
    for letter in word:
        cofactors.append(3 * cofactors[-1] + (1 << (sums[-1] + 7)))
        sums.append(sums[-1] + letter)
    rows = [(3 ** i, cofactor - (1 << (total + 7)))
            for i, (total, cofactor) in enumerate(zip(sums, cofactors))]
    precisions = [total + 8 for total in sums]
    modulus = 1 << precisions[-1]
    residue = -rows[-1][1] * pow(rows[-1][0], -1, modulus) % modulus
    return sums, cofactors, precisions, rows, residue


def generators(rows, precisions, residue, target, witness):
    scales = [1 << max(0, target - precision) for precision in precisions]
    weighted = [(scale * a, scale * d) for scale, (a, d) in zip(scales, rows)]
    vertical = [0] * len(rows)
    vertical[witness], vertical[witness + 1] = -3, 1 if target == precisions[witness] else 2
    x, y = weighted[0][0], weighted[-1][0]
    first = [0] * len(rows)
    first[0] = pow(x, -1, y)
    first[-1] = (1 - first[0] * x) // y
    first_pair = dot_rows(first, weighted)
    shift = (first_pair[1] + residue) // (1 << target)
    unit = [a - shift * b for a, b in zip(first, vertical)]
    return scales, weighted, unit, vertical


def original_coefficients(pair, target, residue, basis):
    scales, _, unit, vertical = basis
    a, d = pair
    if (a * residue + d) % (1 << target):
        raise ValueError('pair outside congruence lattice')
    z = (a * residue + d) // (1 << target)
    return [scale * (a * u + z * v) for scale, u, v in zip(scales, unit, vertical)]


def local_generator_controls():
    cases = (((1,), 0, 19), ((2, 1), 3, 73),
             ((3, 1, 2, 3), 2, 137), ((2, 3, 1, 4, 2), 51, 13))
    for word, incoming_sum, incoming_cofactor in cases:
        sums, cofactors, precisions, rows, residue = local_data(word, incoming_sum, incoming_cofactor)
        witness = word.index(1)
        check(residue % 2 == 1 and all((a * residue + d) % (1 << precision) == 0
              for (a, d), precision in zip(rows, precisions)),
              'all_prefix_congruences_from_unshifted_cofactors')
        # A large ordinary representative gives positive odd endpoints.
        representative = residue + (1 << precisions[-1]) * (1 + abs(incoming_cofactor))
        states = [(3 ** i * representative + cofactor) // (1 << (total + 7))
                  for i, (total, cofactor) in enumerate(zip(sums, cofactors))]
        check(all(state > 0 and state % 2 for state in states),
              'ordinary_word_realization_is_positive_and_odd')
        check(all(v2(3 * states[i] + 1) == letter
                  and (3 * states[i] + 1) >> letter == states[i + 1]
                  for i, letter in enumerate(word)),
              'ordinary_word_realization_has_exact_valuations')
        for target in sorted({precisions[witness], precisions[witness] + 1, precisions[-1]}):
            basis = generators(rows, precisions, residue, target, witness)
            scales, weighted, unit, vertical = basis
            check(dot_rows(vertical, weighted) == (0, 1 << target),
                  'both_vertical_generator_boundary_cases')
            check(dot_rows(unit, weighted) == (1, -residue),
                  'unit_generator_from_modular_inverse')
            selected = sorted({0, witness, witness + 1, len(word)})
            check(determinant_index(weighted) == 1 << target
                  and determinant_index([weighted[i] for i in selected]) == 1 << target,
                  'all_rows_and_four_rows_have_exact_index')
            support = {i for i, (u, v) in enumerate(zip(unit, vertical)) if u or v}
            check(support <= set(selected), 'constructed_generators_use_only_four_rows')
            for a, z in ((1, 0), (-5, 10)):
                pair = (a, (1 << target) * z - a * residue)
                coefficients = original_coefficients(pair, target, residue, basis)
                check(dot_rows(coefficients, rows) == pair
                      and all(not coefficient or precision + v2(coefficient) >= target
                              for coefficient, precision in zip(coefficients, precisions)),
                      'coefficient_converse_retains_each_precision')
                common = gcd(*pair)
                reduced = tuple(coordinate // common for coordinate in pair)
                reduced_coefficients = original_coefficients(reduced, target, residue, basis)
                check(common % 2 == 1 and dot_rows(reduced_coefficients, rows) == reduced
                      and all(not coefficient or precision + v2(coefficient) >= target
                              for coefficient, precision in zip(reduced_coefficients, precisions)),
                      'odd_factor_saturation_has_new_coefficient_representation')


def boundary_controls():
    for word, extra in (((3,), 1), ((2, 1), 2)):
        _, _, precisions, rows, _ = local_data(word, 0, 73)
        check(determinant_index(rows) == 1 << (precisions[0] + extra),
              'missing_or_ineligible_valuation_one_prevents_claimed_index')
    _, _, precisions, rows, _ = local_data((2, 2, 2), 0, 73)
    check(determinant_index(rows) == 0, 'all_two_rank_one_boundary')
    _, _, precisions, rows, _ = local_data((1,), 0, 73)
    target = precisions[-1] + 1
    check(all((1 << max(0, target - precision)) * a % 2 == 0
              for (a, _), precision in zip(rows, precisions)),
          'target_above_last_precision_excludes_odd_A')
    _, _, precisions, rows, residue = local_data((2, 1), 0, 73)
    target = precisions[1]
    basis = generators(rows, precisions, residue, target, 1)
    pair = (1, -residue + (1 << target))
    base = original_coefficients(pair, target, residue, basis)
    altered = [3 * c for c in base]
    altered[0] -= 12
    altered[1] += 4
    check(dot_rows(altered, rows) == (3, 3 * pair[1])
          and any(c % 3 for c in altered),
          'odd_reduction_does_not_divide_original_coefficients')
    check(dot_rows(base, rows) == pair,
          'new_representation_restores_reduced_pair')
    even = (2, -2 * residue + (1 << target))
    check((even[0] * residue + even[1]) % (1 << target) == 0
          and (even[0] // 2 * residue + even[1] // 2) % (1 << target) != 0,
          'even_factor_saturation_is_false_at_unchanged_precision')
    _, _, precisions, rows, residue = local_data((1,), 0, 127)
    target = precisions[0]
    basis = generators(rows, precisions, residue, target, 0)
    pair = (1, -1)
    coefficients = original_coefficients(pair, target, residue, basis)
    check(dot_rows(coefficients, rows) == pair
          and max(2, abs(pair[0]).bit_length(), abs(pair[1]).bit_length()) == 2,
          'height_cap_two_matches_a_constructed_primitive_odd_pair')
    check(all(abs(value) < 2 for value in pair)
          and max(2, abs(pair[0]).bit_length(), abs(pair[1]).bit_length()) > 1,
          'height_selection_requires_the_stated_height_floor')


def actual_early_base_controls():
    L = 163
    y = (3 ** 165 + 13) // 128
    totals, cofactors, letters = [0], [13], []
    for index in range(21):
        numerator = 3 * y + 1
        letter = v2(numerator)
        cofactors.append(3 * cofactors[-1] + (1 << (totals[-1] + 7)))
        totals.append(totals[-1] + letter)
        letters.append(letter)
        y = numerator >> letter
    check(letters[:16] == [4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1]
          and totals[16] == 51, 'actual_early_base_retains_protected_prefix')
    anchor, end = 16, 21
    word = tuple(letters[anchor:end])
    check(word == (2, 1, 1, 2, 1), 'actual_early_base_word_is_independently_reconstructed')
    _, _, precisions, rows, residue = local_data(word, totals[anchor], cofactors[anchor])
    source = 3 ** (L + anchor + 2)
    check(source % (1 << precisions[-1]) == residue
          and all(row[1] == cofactors[anchor + i] - (1 << (totals[anchor + i] + 7))
                  for i, row in enumerate(rows)),
          'actual_early_base_full_cofactor_and_source_residue')
    check(all(totals[i] <= (3 ** (L + i + 2)).bit_length() - 1 - L - 7
              for i in range(anchor, end + 1)),
          'actual_early_base_selected_original_guards')
    for target in (precisions[1], precisions[-1]):
        basis = generators(rows, precisions, residue, target, 1)
        pair = (1, -source)
        coefficients = original_coefficients(pair, target, residue, basis)
        check(dot_rows(coefficients, rows) == pair
              and all(not coefficient or precision + v2(coefficient) >= target
                      for coefficient, precision in zip(coefficients, precisions)),
              'actual_zero_pair_has_precision_preserving_coefficients')
    check(source.bit_length() == 287 and source.bit_length() > L + anchor + 2,
          'actual_zero_pair_is_not_a_small_height_certificate')
    DETAILS['actual_base'] = {'anchor': anchor, 'last_endpoint': end,
                              'word': list(word), 'precisions': precisions,
                              'zero_pair_height': source.bit_length(),
                              'scope': 'Early actual base prefix only; no high-charge, shallow-entry or future endpoint assertion.'}


def main():
    local_generator_controls()
    boundary_controls()
    actual_early_base_controls()
    receipt = {
        'status': 'passed', 'reviewer': 'parallel_dynamics_workstream',
        'assertions': sum(COUNTS.values()), 'categories': dict(sorted(COUNTS.items())),
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'details': DETAILS,
        'scope': [
            'Focused independent controls accompany ordinary review of the uniform proof.',
            'Unshifted cofactor construction and a modular-inverse unit generator do not import the authored checker.',
            'Generic ordinary realizations are not prescribed-source trajectories.',
            'Actual source controls retain C_0=13 through the protected prefix and endpoints 16 through 21.',
            'No heavy-charge height theorem, source occupation bound, full nonbase source, historical-suite or Lean replay, or external peer review.'
        ]}
    (HERE / 'lattice_controls.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': receipt['assertions']}, sort_keys=True))


if __name__ == '__main__':
    main()
