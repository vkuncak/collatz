#!/usr/bin/env python3
"""Independent exact controls for cofactors, elimination and the certificate.

Ordinary complete-word representatives, free phases, and lattice test
values below are not claimed to be prescribed-source checkpoints.
"""
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from hashlib import sha256
from itertools import combinations, product
from math import factorial, gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError((category, COUNTS[category]))


def v2(value):
    if value == 0:
        raise ValueError('finite valuation requires a nonzero input')
    value = abs(value)
    return (value & -value).bit_length() - 1


def compositions(total, length):
    if length == 0:
        if total == 0:
            yield ()
        return
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - length + 2):
        for rest in compositions(total - first, length - 1):
            yield (first,) + rest


def word_data(word):
    partials = [0]
    for value in word:
        partials.append(partials[-1] + value)
    length, total = len(word), partials[-1]
    numerator = sum(3 ** (length - 1 - index) * (1 << partials[index])
                    for index in range(length))
    return length, total, numerator, 3 ** length + numerator - (1 << total)


def actual_word(start, word):
    state = start
    for value in word:
        numerator = 3 * state + 1
        if v2(numerator) != value:
            return False, state
        state = numerator >> value
    return True, state


def first_departure_controls():
    for total in range(1, 13):
        for length in range(1, total + 1):
            for word in compositions(total, length):
                _, _, numerator, target = word_data(word)
                neutral = all(value == 2 for value in word)
                check((target == 0) == neutral, 'neutral_iff_all_two_general_words')
                modulus = 1 << (total + 1)
                incoming = ((1 << total) - numerator) * pow(3 ** length, -1, modulus) % modulus + modulus
                valid, terminal = actual_word(incoming, word)
                check(valid and terminal % 2 == 1, 'ordinary_full_word_representative')
                check((1 << total) * (terminal - 1) == 3 ** length * (incoming - 1) + target,
                      'shifted_actual_endpoint_identity')
                if neutral:
                    check(v2(incoming - 1) >= 2 * length + 1
                          and v2(terminal - 1) == v2(incoming - 1) - 2 * length,
                          'neutral_incoming_valuation_drop')
                else:
                    h = next(index for index, value in enumerate(word) if value != 2)
                    expected = 2 * h + (1 if word[h] == 1 else 2)
                    check(v2(target) == expected <= total, 'first_nonzero_term_precision')
                    check(v2(incoming - 1) == expected, 'actual_incoming_precision')
    check(v2(5 - 1) != v2(word_data((1,))[3]) and (3 * 5 + 1) // 2 == 8,
          'terminal_oddness_is_needed')


def coarse_words():
    return [internal + (crossing,) for length in range(4)
            for total in range(10) for internal in compositions(total, length)
            for crossing in range(1, 8)]


def ratio_and_neutral_controls():
    words = coarse_words()
    check(len(words) == 910 and len(set(words)) == 910, 'complete_coarse_vocabulary')
    extrema = []
    source_total = 51
    scale = 1 << (source_total + 7)
    for word in words:
        length, total, numerator, target = word_data(word)
        extrema.append((target, word))
        if target == 0:
            shifted = (1 << 100) + 1
            ratio = F(3 ** length * shifted, 3 ** length * shifted)
            check(ratio == 1 and ratio.denominator == 1, 'neutral_height_exception')
            continue
        odd_part = abs(target) >> v2(target)
        shifted = odd_part * ((1 << (source_total + 23)) + 1)
        terminal_shifted = 3 ** length * shifted + scale * target
        ratio = F(terminal_shifted, 3 ** length * shifted)
        divisor = gcd(3 ** length * shifted, target)
        check(terminal_shifted > 0 and shifted % 2 == terminal_shifted % 2 == 1,
              'positive_odd_ratio_controls')
        check(divisor == odd_part, 'maximal_odd_gcd_stress_case')
        check(ratio.denominator == 3 ** length * shifted // divisor,
              'exact_reduced_ratio_denominator')
        check(ratio.denominator > 3 ** length * (1 << (source_total + 6)),
              'nonneutral_reduced_height_lower_bound')
        difference = ratio - 1
        check(v2(difference.numerator) - v2(difference.denominator)
              == source_total + 7 + v2(target), 'normalized_ratio_dyadic_precision')
    check(min(extrema) == (-65012, (9, 7)) and max(extrema) == (1516, (7, 1, 1, 1)),
          'coarse_word_target_extrema')
    # The gcd simplification needs an odd shifted cofactor.
    check(gcd(12, 12 + 128 * 2) != gcd(12, 2), 'odd_shifted_cofactor_hypothesis_needed')
    for slack, steps in ((9, 24), (6, 16)):
        check((1 << (slack + 1)) * 3 ** steps > 4 ** steps,
              'neutral_run_possible_below_phase_ceiling')
        check((1 << (slack + 1)) * 3 ** (steps + 1) < 4 ** (steps + 1),
              'neutral_run_impossible_at_next_step')
        gamma = (1 << slack) * F(127, 64)
        check(gamma * F(3, 4) ** steps >= 1 and gamma * F(3, 4) ** (steps + 1) < 1,
              'free_phase_neutral_run_attainment')


def extended_gcd(a, b):
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    divisor, left, right = extended_gcd(b, a % b)
    return divisor, right, left - (a // b) * right


def bezout(values):
    divisor, coefficients = 0, []
    for value in values:
        following, old, new = extended_gcd(divisor, value)
        coefficients = [old * coefficient for coefficient in coefficients] + [new]
        divisor = following
    return divisor, coefficients


def lattice_controls():
    families = ((2, 2, 2), (1, 1, 1), (3, 2, 3), (4, 2, 2),
                (4, 3), (5, 2, 2), (5, 3), (7, 1, 1, 1), (2, 3, 1, 1, 1))
    scale, incoming = 128, (1 << 40) + 13
    for word in families:
        data = [word_data(word[:index]) for index in range(1, len(word) + 1)]
        alphas = [3 ** length for length, _, _, _ in data]
        targets = [target for _, _, _, target in data]
        divisor, bezout_coefficients = bezout(targets)
        vectors = [(1, incoming)] + [(alpha, alpha * incoming + scale * target)
                                    for alpha, target in zip(alphas, targets)]
        minors = [abs(left[0] * right[1] - left[1] * right[0])
                  for left, right in combinations(vectors, 2)]
        check(reduce(gcd, minors, 0) == scale * divisor, 'lattice_determinant_via_all_minors')
        check(sum(c * t for c, t in zip(bezout_coefficients, targets)) == divisor,
              'bezout_exact_vertical_generator')
        for coefficient, vertical in product((-9, -3, -1, 1, 3, 9), (-5, -2, -1, 0, 1, 2, 5)):
            lambdas = [vertical * c for c in bezout_coefficients]
            incoming_lambda = coefficient - sum(c * alpha for c, alpha in zip(lambdas, alphas))
            target = incoming_lambda * incoming + sum(c * vector[1]
                     for c, vector in zip(lambdas, vectors[1:]))
            check(target == coefficient * incoming + scale * divisor * vertical,
                  'lattice_reverse_inclusion')
            if divisor and gcd(coefficient, vertical) == 1:
                check(gcd(coefficient, target) == gcd(coefficient, divisor),
                      'primitive_odd_source_coefficient_reduction')
        # Form a nonzero coefficient vector whose incoming source coefficient vanishes.
        count = len(data)
        seeds = [(-1) ** index * 2 ** (count - 2 - index) for index in range(count - 1)]
        lambdas = [seed * 3 ** (count - data[index][0]) for index, seed in enumerate(seeds)]
        lambdas.append(-sum(seeds))
        check(sum(c * alpha for c, alpha in zip(lambdas, alphas)) == 0,
              'linear_source_and_cofactor_cancellation')
        precision = 1 + min(total + v2(c) for c, (_, total, _, _) in zip(lambdas, data) if c)
        remainder = sum(c * (numerator - (1 << total))
                        for c, (_, total, numerator, _) in zip(lambdas, data))
        check(remainder % (1 << precision) == 0,
              'cancelling_divisibility_is_ordinary_word_identity')
    check(gcd(4, 4 * 3 + 128 * 2) != gcd(4, 2), 'primitive_even_A_needs_dyadic_analysis')
    check(gcd(3, 3 * 3 + 128 * 2 * 3) != gcd(3, 2), 'primitive_representation_is_needed')
    check(gcd(3, 3 * 5 + 3) != gcd(3, 1), 'dyadic_Q_hypothesis_is_needed')
    # Separate C data lies outside the K(E+C)-only proposition.
    first_e, first_c, second_e, second_c = 11, 29, 17, 23
    alpha, beta = 9, -384
    first_state, second_state = alpha * (first_e + first_c) + beta, alpha * (second_e + second_c) + beta
    check(first_state == second_state and first_e != second_e, 'transported_totals_only_see_sum')
    check((first_state - alpha * first_c - beta) // alpha == first_e,
          'separate_cofactor_input_restores_source_term')


def numerical_cancellation_control():
    scale, multiple, L = 1 << 58, 65536, 24
    incoming = 16 * scale * multiple + 1
    following = 9 * incoming - 16 * scale
    left, right = 1 - 9 * multiple, multiple
    check(left + 9 * right == 1 and left * incoming + right * following == 1,
          'small_combination_despite_individual_heights')
    placeholder = scale * (16 * (1 << L) + 16) - 1
    cofactor = incoming + scale
    state = (placeholder + cofactor) // scale
    gamma = F(placeholder, scale * (1 << L))
    carry = F(cofactor, scale) / gamma
    valid, terminal = actual_word(state, (2, 3))
    check(valid and gamma > 16 and carry > 1 << 16, 'ordinary_local_countercontrol_hypotheses')
    check(placeholder % 8 == 7 and all(pow(3, exponent, 8) in (1, 3) for exponent in range(1, 9)),
          'placeholder_is_not_exponential_source')
    check(gamma * F(3, 4) >= 1 and gamma * F(9, 32) >= 1,
          'countercontrol_free_relative_phase_guards')


def small_combination_controls():
    # Reconstruct manageable actual base states; compute cofactors directly
    # from the source identity rather than by the author's cofactor loop.
    L, r, source = 163, 4, (3 ** 165 + 13) // 128
    states, totals = [source], [0]
    for _ in range(214):
        numerator = 3 * states[-1] + 1
        valuation = v2(numerator)
        states.append(numerator >> valuation)
        totals.append(totals[-1] + valuation)
    selected = (16, 207, 209, 212, 214)
    shifted = {}
    for index in selected:
        power = 3 ** (L + index + 2)
        scale = 1 << (totals[index] + 7)
        cofactor = scale * states[index] - power
        shifted[index] = cofactor - scale
        barrier = power.bit_length() - 1 - L - 7
        check(totals[index] <= barrier, 'certificate_actual_selected_guards_only')
        check(shifted[index] % 2 == 1 and states[index] % 2 == 1,
              'certificate_source_row_terminal_oddness')
        check((power + shifted[index]) % (2 * scale) == 0,
              'certificate_full_source_row_congruence')

    majorant = 22000 * 41 ** 6 * 8
    check(majorant == 836018346416000 and 2 * majorant == 1672036692832000,
          'certificate_exact_Yu_majorant')
    check(F(57, 2) ** 2 * 2 < 41 ** 2,
          'certificate_square_root_majorant_by_squaring')
    check(sum(F(4 ** k, factorial(k)) for k in range(7)) > 40,
          'certificate_log_forty_majorant_by_positive_exponential_sum')
    check(3 ** 41 < 1 << 65 and 15 * L - 1368 > 0,
          'certificate_uniform_guard_precision_cap_constants')
    for test_r in (4, 7, 19, 64):
        test_L = 2 * 3 ** test_r + 1
        check(F(25 * test_L + 16, 8) < 3 ** (test_r + 2),
              'certificate_source_exponent_growth_comparison')
        check(F(1297 * test_L, 328) + F(171, 41) < 4 * test_L,
              'certificate_guard_cap_rational_comparison')

    for anchor, endpoints in ((16, (16, 207, 209)), (207, (207, 209, 212))):
        power = 3 ** (L + anchor + 2)
        alphas = [3 ** (index - anchor) for index in endpoints]
        for coefficients in product((-8, -3, 0, 1, 4), repeat=3):
            coefficient = sum(lam * alpha for lam, alpha in zip(coefficients, alphas))
            if coefficient % 2 == 0:
                continue
            denominator = sum(lam * shifted[index] for lam, index in zip(coefficients, endpoints))
            common = gcd(coefficient, denominator)
            reduced_a, reduced_d = coefficient // common, denominator // common
            height = max(2, abs(reduced_a).bit_length(), abs(reduced_d).bit_length())
            precision = min(totals[index] + 8 + v2(lam)
                            for lam, index in zip(coefficients, endpoints) if lam)
            combined = coefficient * power + denominator
            state_sum = sum(lam * (1 << (totals[index] + 7)) * (states[index] - 1)
                            for lam, index in zip(coefficients, endpoints))
            check(combined == state_sum, 'certificate_combination_via_independent_state_sum')
            check(denominator % 2 == common % 2 == 1,
                  'certificate_odd_A_forces_odd_denominator_and_gcd')
            check(combined % (1 << precision) == 0,
                  'certificate_coefficient_minimum_is_guaranteed_precision')
            check(precision < 4 * L, 'certificate_selected_guard_precision_cap')
            check(abs(reduced_a) < 1 << height and abs(reduced_d) < 1 << height,
                  'certificate_reduced_bit_height_majorant')
            check(height + 4 <= 3 * height < 10 * height,
                  'certificate_signed_principal_log_divided_by_ten_majorant')
            if combined:
                check(v2(combined) == v2(reduced_a * power + reduced_d) >= precision,
                      'certificate_odd_reduction_preserves_actual_precision')
            check(precision < 2 * majorant * height * (r + 2),
                  'certificate_actual_base_controls_do_not_meet_rejection_threshold')

    endpoints, coefficients = (16, 207, 209), (-2, -2, -1)
    precision_terms = [totals[index] + 8 + v2(lam)
                       for lam, index in zip(coefficients, endpoints)]
    combined = sum(lam * (1 << (totals[index] + 7)) * (states[index] - 1)
                   for lam, index in zip(coefficients, endpoints))
    check(min(precision_terms) == 60 and v2(combined) == 62,
          'certificate_guaranteed_precision_can_be_strict')
    check(combined % (1 << max(precision_terms)) != 0,
          'certificate_replacing_coefficient_minimum_by_maximum_is_invalid')

    left, right = 4 * (states[212] - 1), -(states[209] - 1) // 2
    coefficient, denominator = 9 * left + 243 * right, left * shifted[209] + right * shifted[212]
    check(8 * (states[212] - 1) == 27 * (states[209] - 1) + 38,
          'certificate_actual_zero_combination_word_identity')
    check(coefficient == 171 and denominator == -171 * 3 ** 372,
          'certificate_actual_zero_expression_control')
    common = gcd(coefficient, denominator)
    height = max(2, abs(coefficient // common).bit_length(), abs(denominator // common).bit_length())
    precision = min(totals[209] + 8 + v2(left), totals[212] + 8 + v2(right))
    check(common == 171 and height == 590 and precision == 431,
          'certificate_actual_zero_reduction_and_precision')
    check(coefficient * 3 ** 372 + denominator == 0 and precision < 4 * L,
          'certificate_finite_minimum_cap_does_not_cap_infinite_zero_valuation')
    check(height > 372 >= L and 4 * L < 2 * majorant * height * (r + 2),
          'certificate_zero_case_excluded_only_under_certificate_threshold')


def main():
    first_departure_controls()
    ratio_and_neutral_controls()
    lattice_controls()
    numerical_cancellation_control()
    small_combination_controls()
    receipt = {
        'status': 'passed', 'reviewer': 'parallel_source_strategy_workstream',
        'assertions': sum(COUNTS.values()), 'categories': dict(sorted(COUNTS.items())),
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': [
            'Independent exact controls supporting ordinary proof review.',
            'All positive words of total at most twelve and the 910-word coarse envelope are finite controls.',
            'Ordinary complete-word representatives and free-phase examples are not claimed prescribed-source checkpoints.',
            'Lattice controls test both inclusions, determinant, and essential parity/primitivity restrictions.',
            'The certificate controls reconstruct only the actual base source and assert guards only at selected endpoints.',
            'Finite certificate controls do not test the external Yu theorem or produce a combination from heavy charge.',
            'No prescribed-source charge upper bound, full nonbase source, historical-suite replay, Lean proof, or external peer review.'
        ]
    }
    (HERE / 'controls.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': receipt['assertions']}, sort_keys=True))


if __name__ == '__main__':
    main()
