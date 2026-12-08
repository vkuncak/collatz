#!/usr/bin/env python3
"""Exact controls for the precision-weighted lattice and its converse."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FROZEN = ROOT / "research_directions/source-cofactor-relations-2026-12-08"
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if value == 0:
        raise ValueError("zero is not assigned a finite valuation")
    value = abs(value)
    return (value & -value).bit_length() - 1


def egcd(a, b):
    old_r, r, old_s, s, old_t, t = a, b, 1, 0, 0, 1
    while r:
        quotient = old_r // r
        old_r, r = r, old_r - quotient * r
        old_s, s = s, old_s - quotient * s
        old_t, t = t, old_t - quotient * t
    return old_r, old_s, old_t


def determinant(left, right):
    return left[0] * right[1] - right[0] * left[1]


def combine(coefficients, rows):
    return tuple(sum(coefficient * row[coordinate]
                     for coefficient, row in zip(coefficients, rows))
                 for coordinate in (0, 1))


def minor_gcd(rows):
    result = 0
    for left, right in combinations(rows, 2):
        result = gcd(result, determinant(left, right))
    return result


def data(word, incoming_total, incoming_m):
    totals, shifted = [incoming_total], [incoming_m]
    for letter in word:
        shifted.append(3 * shifted[-1]
                       + (1 << (totals[-1] + 7)) * (4 - (1 << letter)))
        totals.append(totals[-1] + letter)
    precisions = [total + 8 for total in totals]
    rows = [(3 ** index, value) for index, value in enumerate(shifted)]
    modulus = 1 << precisions[-1]
    residue = (-shifted[-1] * pow(3 ** len(word), -1, modulus)) % modulus
    return totals, precisions, rows, residue


def weighted_rows(rows, precisions, target):
    scales = [1 << max(0, target - precision) for precision in precisions]
    return scales, [(scale * row[0], scale * row[1])
                    for scale, row in zip(scales, rows)]


def basis_coefficients(rows, precisions, residue, target, witness):
    scales, weighted = weighted_rows(rows, precisions, target)
    vertical = [0] * len(rows)
    vertical[witness] = -3
    vertical[witness + 1] = 1 if target == precisions[witness] else 2
    common, left, right = egcd(weighted[0][0], weighted[-1][0])
    if common != 1:
        raise AssertionError("first coordinates must be coprime")
    first = [0] * len(rows)
    first[0], first[-1] = left, right
    first_value = combine(first, weighted)
    if (first_value[1] + residue) % (1 << target):
        raise AssertionError("Bezout row must satisfy the congruence")
    adjustment = (first_value[1] + residue) >> target
    unit = [coefficient - adjustment * vertical_coefficient
            for coefficient, vertical_coefficient in zip(first, vertical)]
    return scales, weighted, unit, vertical


def representation(pair, residue, target, scales, unit, vertical):
    a_value, d_value = pair
    if (d_value + residue * a_value) % (1 << target):
        raise ValueError("pair is outside the target congruence")
    multiple = (d_value + residue * a_value) >> target
    weighted_coefficients = [a_value * u + multiple * v
                             for u, v in zip(unit, vertical)]
    return [scale * coefficient for scale, coefficient
            in zip(scales, weighted_coefficients)]


def check_representation(pair, rows, precisions, residue, target, basis, category):
    scales, weighted, unit, vertical = basis
    coefficients = representation(pair, residue, target, scales, unit, vertical)
    check(combine(coefficients, rows) == pair, category + "_exact_pair")
    check(all(not coefficient or precision + v2(coefficient) >= target
              for coefficient, precision in zip(coefficients, precisions)),
          category + "_coefficient_precision")
    return coefficients


def ordinary_realization(word, totals, rows, residue):
    # This is an ordinary positive odd start for the word. It is deliberately
    # not asserted to be the prescribed exponential source.
    representative = residue + (1 << (totals[-1] + 8))
    initial_q = 1 << (totals[0] + 7)
    numerator = representative + rows[0][1] + initial_q
    check(numerator % initial_q == 0, "ordinary_realization_initial_integrality")
    state = numerator // initial_q
    check(state > 0 and state % 2 == 1, "ordinary_realization_initial_oddness")
    for index, letter in enumerate(word, 1):
        numerator = 3 * state + 1
        check(v2(numerator) == letter, "ordinary_realization_exact_valuation")
        state = numerator >> letter
        q_value = 1 << (totals[index] + 7)
        check(q_value * state == 3 ** index * representative + rows[index][1] + q_value,
              "ordinary_realization_endpoint_identity")


def short_word_controls():
    words_checked = precisions_checked = 0
    for length in range(1, 5):
        for word in product(range(1, 5), repeat=length):
            if 1 not in word:
                continue
            words_checked += 1
            incoming_total = (sum(word) + length) % 4
            incoming_m = 1 + 2 * sum((index + 1) * letter for index, letter in enumerate(word))
            totals, precisions, rows, residue = data(word, incoming_total, incoming_m)
            first_one = word.index(1)
            ordinary_realization(word, totals, rows, residue)
            check(residue % 2 == 1, "complete_word_residue_odd")
            for index, (row, precision) in enumerate(zip(rows, precisions)):
                check((row[0] * residue + row[1]) % (1 << precision) == 0,
                      "all_prefix_residues_compatible")
            targets = {precisions[first_one], precisions[-1],
                       (precisions[first_one] + precisions[-1]) // 2}
            for target in sorted(targets):
                precisions_checked += 1
                basis = basis_coefficients(rows, precisions, residue, target, first_one)
                scales, weighted, unit, vertical = basis
                check(combine(vertical, weighted) == (0, 1 << target),
                      "explicit_vertical_generator")
                check(combine(unit, weighted) == (1, -residue),
                      "explicit_unit_generator")
                check(gcd(*(row[0] for row in weighted)) == 1,
                      "weighted_first_coordinates_coprime")
                check(minor_gcd(weighted) == 1 << target, "independent_all_minors_index")
                four = sorted({0, first_one, first_one + 1, length})
                check(minor_gcd([weighted[index] for index in four]) == 1 << target,
                      "independent_four_rows_index")
                for witness, letter in enumerate(word):
                    if letter == 1 and precisions[witness] <= target:
                        check(v2(determinant(weighted[witness], weighted[-1])) == target,
                              "valuation_one_final_minor_precision")
                for a_value, multiple in ((1, 1), (-3, 2), (5, -1)):
                    pair = (a_value, -residue * a_value + (1 << target) * multiple)
                    check_representation(pair, rows, precisions, residue, target, basis,
                                         "constructed_converse")
                pair = (3, 3 * (-residue + (1 << target)))
                common = gcd(abs(pair[0]), abs(pair[1]))
                check(common == 3, "odd_reduction_common_factor")
                reduced = tuple(coordinate // common for coordinate in pair)
                check_representation(reduced, rows, precisions, residue, target, basis,
                                     "odd_reduction_new_representation")
    DETAILS["short_words"] = {
        "words": words_checked, "precision_instances": precisions_checked,
        "alphabet": [1, 2, 3, 4], "lengths": [1, 2, 3, 4],
        "target_choices": "first admissible precision, midpoint, final precision (duplicates removed)",
        "scope": "Formal affine rows and ordinary positive odd realizations with arbitrary incoming odd cofactors; no prescribed-source or guard claim.",
    }


def reduction_and_boundary_controls():
    word = (2, 1)
    totals, precisions, rows, residue = data(word, 0, 73)
    target, witness = precisions[1], 1
    basis = basis_coefficients(rows, precisions, residue, target, witness)
    scales, weighted, unit, vertical = basis
    base_pair = (1, -residue + (1 << target))
    base_coefficients = representation(base_pair, residue, target, scales, unit, vertical)
    # 4*w_1-3*w_0=0 because the first letter is two. Add this zero
    # representation after multiplying the base pair by three.
    coefficients = [3 * coefficient for coefficient in base_coefficients]
    coefficients[0] -= 3 * scales[0]
    coefficients[1] += 4 * scales[1]
    pair = tuple(3 * coordinate for coordinate in base_pair)
    check(combine(coefficients, rows) == pair, "odd_reduction_nondisible_coefficients_pair")
    check(any(coefficient % 3 for coefficient in coefficients),
          "odd_reduction_does_not_require_dividing_original_coefficients")
    check_representation(base_pair, rows, precisions, residue, target, basis,
                         "odd_reduction_after_new_coefficients")
    even_pair = (2, -2 * residue + (1 << target))
    check((even_pair[1] + residue * even_pair[0]) % (1 << target) == 0,
          "even_pair_before_division_in_lattice")
    reduced_even = tuple(coordinate // 2 for coordinate in even_pair)
    check((reduced_even[1] + residue * reduced_even[0]) % (1 << target) != 0,
          "even_division_can_leave_precision_lattice")

    failures = []
    for word, expected_extra in (((3,), 1), ((2, 1), 2)):
        totals, precisions, rows, residue = data(word, 0, 73)
        target = precisions[0]
        _, weighted = weighted_rows(rows, precisions, target)
        check(minor_gcd(weighted) == 1 << (target + expected_extra),
              "missing_or_late_one_index_countercontrol")
        failures.append({"word": list(word), "B": target,
                         "actual_index": 1 << (target + expected_extra),
                         "proposed_index_without_hypothesis": 1 << target})
    totals, precisions, rows, residue = data((2, 2, 2), 0, 73)
    _, weighted = weighted_rows(rows, precisions, precisions[-1])
    check(minor_gcd(weighted) == 0, "all_two_word_rank_one")
    totals, precisions, rows, residue = data((1,), 0, 73)
    _, weighted = weighted_rows(rows, precisions, precisions[-1] + 1)
    check(gcd(*(row[0] for row in weighted)) % 2 == 0,
          "above_final_precision_excludes_odd_first_coordinate")
    DETAILS["boundary_failures"] = failures


def height_selection_controls():
    matches = 0
    for word, incoming_m in (((1,), 1), ((2, 1), 73), ((3, 1, 2), 137)):
        totals, precisions, rows, residue = data(word, 0, incoming_m)
        witness = word.index(1)
        target = precisions[witness]
        basis = basis_coefficients(rows, precisions, residue, target, witness)
        for height in (2, 3):
            for a_value in range(1, 1 << height, 2):
                for d_value in range(1 - (1 << height), 1 << height, 2):
                    if gcd(a_value, abs(d_value)) != 1:
                        continue
                    if (d_value + residue * a_value) % (1 << target):
                        continue
                    matches += 1
                    check(max(2, a_value.bit_length(), abs(d_value).bit_length()) <= height,
                          "bounded_odd_pair_reduced_height")
                    check_representation((a_value, d_value), rows, precisions, residue,
                                         target, basis, "bounded_odd_pair_converse")
                    numerator = (d_value + residue * a_value) >> target
                    check(gcd(a_value, abs(numerator)) == 1,
                          "rational_approximation_coprimality")
    check(matches > 0, "bounded_odd_pair_controls_present")
    DETAILS["bounded_pair_controls"] = {
        "matches": matches, "height_caps": [2, 3],
        "scope": "Generic word data only; no heavy-charge or prescribed-source small-height assertion.",
    }


def actual_base_controls():
    L = 163
    totals, cofactors = [0], [13]
    states, letters = [(3 ** 165 + 13) // 128], []
    for _ in range(212):
        numerator = 3 * states[-1] + 1
        letter = v2(numerator)
        cofactors.append(3 * cofactors[-1] + (1 << (totals[-1] + 7)))
        totals.append(totals[-1] + letter)
        states.append(numerator >> letter)
        letters.append(letter)
    anchor, end = 207, 212
    word = tuple(letters[anchor:end])
    check(word == (2, 3, 1, 1, 1), "actual_base_word")
    incoming_m = cofactors[anchor] - (1 << (totals[anchor] + 7))
    local_totals, precisions, rows, residue = data(word, totals[anchor], incoming_m)
    power = 3 ** (L + anchor + 2)
    check(power % (1 << precisions[-1]) == residue, "actual_base_prescribed_power_residue")
    for index, row in enumerate(rows):
        original_index = anchor + index
        check(row[1] == cofactors[original_index] - (1 << (totals[original_index] + 7)),
              "actual_base_full_prefix_cofactor_retained")
        barrier = (3 ** (L + original_index + 2)).bit_length() - 1 - L - 7
        check(totals[original_index] <= barrier, "actual_base_selected_guard")
    witness = word.index(1)
    targets = list(range(precisions[witness], precisions[-1] + 1))
    for target in targets:
        basis = basis_coefficients(rows, precisions, residue, target, witness)
        check(minor_gcd(basis[1]) == 1 << target, "actual_base_precision_lattice_index")
        check_representation((1, -power), rows, precisions, residue, target, basis,
                             "actual_base_zero_pair_represented")
    check(power.bit_length() == 590 and power.bit_length() > L + anchor + 2,
          "actual_base_zero_pair_height_large")
    DETAILS["actual_base"] = {
        "r": 4, "L": L, "anchor": anchor, "last_endpoint": end,
        "word": list(word), "P_i": precisions, "admissible_B_checked": targets,
        "zero_pair": ["1", "-3^372"], "zero_pair_height": 590,
        "scope": "The actual manageable base only. The zero pair is represented with source-dependent coefficients; it is not a small-height certificate.",
    }


def main():
    short_word_controls()
    reduction_and_boundary_controls()
    height_selection_controls()
    actual_base_controls()
    paths = (
        HERE / "PRECISION_CONSTRAINED_LATTICE.md",
        HERE / "report_fragment.tex", HERE / "verify_precision_lattice.py",
        FROZEN / "arithmetic/ELIMINATION_LIMITATION.md",
        FROZEN / "arithmetic/SMALL_COMBINATION_CERTIFICATE.md",
        FROZEN / "dynamics/NORMALIZED_COFACTOR_POTENTIAL.md",
        FROZEN / "strategy/BOUNDED_ODD_GCD.md",
    )
    result = {
        "status": "passed", "parent_component": "cba54f8743c93f79a779454a1b716afacc4784ce",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in paths},
        "scope": [
            "Exact finite controls of row generators, compatible residues, all-minor indices, odd reduction, boundary failures and coefficient recovery.",
            "Uniform lattice equality and height-selection equivalence have ordinary proofs separate from these controls.",
            "No height bound from heavy charge, source occupation bound or nonbase full trajectory is asserted.",
            "No frozen source edits, historical-suite replay, Lean replay or external peer review.",
        ],
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "assertions": result["assertions"],
                      "categories": result["categories"], "sha256": result["sha256"]}, indent=2))


if __name__ == "__main__":
    main()
