#!/usr/bin/env python3
"""Exact controls for the deepest-prefix criterion and its global scope."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / 'research_directions').is_dir())
COMPONENT = HERE.parent
COUNTS = Counter()
DETAILS = {}


def check(value, category):
    if not value:
        raise AssertionError(category)
    COUNTS[category] += 1


def v3(n):
    if n <= 0:
        raise ValueError('positive valuation argument required')
    e = 0
    while n % 3 == 0:
        n //= 3
        e += 1
    return e


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def build_prefixes(last=38):
    """Construct actual inverse paths at20, with a separate normalized recurrence."""
    U, Z, D, word = 3, 80, 2, 'EE'
    result = {}
    for N in range(3, last + 1):
        k = N - 3
        result[N] = {'N': N, 'U': U, 'Z': Z, 'D': D, 'k': k, 'word': word,
                     'e': v3(U), 'M': N + v3(U), 'r0': max(3, 2 * D - 3 * k)}
        correction = {80: 0, 53: 6, 26: 12}[Z % 81]
        if U % 3 == 0:
            next_U = 2 * U // 3
        elif U % 3 == 2:
            next_U = (128 * U - 7) // 3
        else:
            next_U = (8192 * U - 455) // 3
        Z = (2 * Z - 1) // 3 * 2**correction
        U, D, word = next_U, D + 1 + correction, word + 'O' + 'E' * correction
    return result


PREFIXES = build_prefixes()


def prefix_controls():
    rows = []
    for N in list(range(3, 18)) + [32, 33, 34, 35]:
        p = PREFIXES[N]
        U, D, k, e, r0 = (p[key] for key in ('U', 'D', 'k', 'e', 'r0'))
        check(p['Z'] == 27 * U - 1 and len(p['word']) == D
              and p['word'].count('O') == k,
              'actual_prefix_and_normalized_recurrence_agree')
        C = 20 * 2**D - p['Z'] * 3**k
        check(C >= 0 and 2**(D + r0) < 3**(k + r0)
              and 2**r0 * C + 3**k * (3**r0 - 2**r0) > 0,
              'base_run_affine_slope_and_offset_are_strict')
        check(e <= r0 - 3,
              'eligible_run_is_strictly_longer_than_base_valuation')
        end = PREFIXES[N + e]
        check(end['word'] == p['word'] + 'O' * e
              and end['U'] == 2**e * (U // 3**e)
              and end['D'] == D + e and end['e'] == 0,
              'whole_constant_annulus_block_is_only_odd_inversions')
        check(end['r0'] == r0 - e,
              'eligible_run_threshold_shifts_exactly_along_duplicate_block')
        rows.append({key: p[key] for key in ('N', 'D', 'U', 'e', 'M', 'r0')})
    check(all(PREFIXES[N + 1]['M'] >= PREFIXES[N]['M'] for N in range(3, 38)),
          'selected_annulus_index_is_nondecreasing')
    check(PREFIXES[17]['U'] == 50648833853554746743572187667
          and PREFIXES[17]['U'] % 9 == 3
          and PREFIXES[16]['M'] == 16 and PREFIXES[17]['M'] == 18,
          'exact_integer_certificate_for_the_missing_annulus17')
    check(PREFIXES[32]['e'] == 3 and all(PREFIXES[N]['M'] == 35 for N in range(32, 36)),
          'duplicate_block_longer_than_one_step_is_present')
    DETAILS['prefix_scope_rows'] = rows


def forced_test(x, N):
    if x <= 20 or (x - 20) % 3**N:
        return None
    p = PREFIXES[N]
    H = p['U'] + 2**p['D'] * ((x - 20) // 3**N)
    b = v3(H)
    r, unit = b + 2, H // 3**b
    if r < p['r0'] or pow(2, r, 9) * unit % 9 != 7:
        return None
    return {'N': N, 'r': r, 'y': 3 * 2**r * unit - 1,
            'inverse_word': p['word'] + 'O' * r}


def selected_source(N, r, parameter=0):
    p = PREFIXES[N]
    beta = 7 * pow(2, -r, 9) % 9
    modulus = 3**r
    residue = (3**(r - 2) * beta - p['U']) * pow(2**p['D'], -1, modulus) % modulus
    return 20 + 3**N * (residue + modulus * parameter)


def complete_forward(x, inverse_word):
    for letter in reversed(inverse_word):
        if x % 2 != int(letter == 'O'):
            return None
        x = T(x)
    return x


def collapse_controls():
    records = []
    for N in (3, 5, 9, 13, 17, 32):
        for extra in (0, 1):
            r = PREFIXES[N]['r0'] + extra
            for parameter in (0, 1):
                x = selected_source(N, r, parameter)
                M = v3(x - 20)
                passes = [answer for n in range(3, M + 1)
                          if (answer := forced_test(x, n)) is not None]
                deepest = forced_test(x, M)
                check(M == PREFIXES[N]['M'],
                      'accepted_source_has_the_exact_annulus_of_its_prefix')
                check(deepest is not None and passes and passes[-1]['N'] == M,
                      'all_depth_search_is_detected_by_the_single_deepest_test')
                check(all(answer['y'] == deepest['y']
                          and answer['inverse_word'] == deepest['inverse_word'] for answer in passes),
                      'overlapping_depths_give_identical_words_and_targets')
                check(0 < deepest['y'] < x and deepest['y'] % 27 == 20
                      and complete_forward(deepest['y'], deepest['inverse_word']) == x,
                      'deepest_result_is_an_actual_smaller_same_set_ancestor')
                if parameter == 0 and extra == 0:
                    records.append({'constructed_N': N, 'constructed_r': r,
                                    'source_valuation': M, 'passing_depths': [a['N'] for a in passes],
                                    'deepest_r': deepest['r'], 'source_bit_length': x.bit_length(),
                                    'target_bit_length': deepest['y'].bit_length(),
                                    'common_word_length': len(deepest['inverse_word'])})
    old, deep = forced_test(1154, 3), forced_test(1154, 4)
    check(old['r'] == 4 and deep['r'] == 3 and old['y'] == deep['y'] == 911
          and old['inverse_word'] == deep['inverse_word'] == 'EEOOOO',
          'known_N3_N4_overlap_is_the_identical_complete_certificate')
    check(deep['r'] != 4 + 23 * (4 - 3),
          'deepest_eligible_test_must_not_be_replaced_by_canonical_run_choice')
    DETAILS['actual_all_depth_comparisons'] = records


def parity_residue(word):
    """Independent digit lifting through actual shortcut iterates."""
    residue = 0
    for index, bit in enumerate(word):
        choices = []
        for x in (residue, residue + 2**index):
            y = x
            for _ in range(index):
                y = T(y)
            if y % 2 == int(bit):
                choices.append(x)
        if len(choices) != 1:
            raise AssertionError('parity lift is not unique')
        residue = choices[0]
    return residue


def annulus_word_class(word, unit):
    binary = 2**len(word)
    ternary = 3**18
    a = 20 + unit * 3**17
    parameter = (parity_residue(word) - a) * pow(ternary, -1, binary) % binary
    return a + ternary * parameter, ternary * binary


def progression_states(base, slope, word):
    states = [(base, slope)]
    for bit in word:
        if base % 2 != int(bit) or slope % 2:
            raise AssertionError('universal progression parity mismatch')
        if bit == '1':
            base, slope = (3 * base + 1) // 2, 3 * slope // 2
        else:
            base, slope = base // 2, slope // 2
        states.append((base, slope))
    return states


def annulus_and_binary_controls():
    records = []
    words = ['0', '1', '10101'] + ['111100' * h + '0000011' for h in (1, 15, 53)]
    for word in words:
        for unit in (1, 2):
            x, stride = annulus_word_class(word, unit)
            states = progression_states(x, stride, word)
            check(v3(x - 20) == 17 and stride % 3**18 == 0,
                  'each_binary_intersection_preserves_the_exact_source_annulus')
            check(x > 0 and len(states) == len(word) + 1 and states[-1][0] > 0,
                  'arbitrary_selected_binary_prefix_is_actual_on_an_infinite_progression')
            check(all(forced_test(x, N) is None for N in range(3, 18))
                  and all(forced_test(x + stride, N) is None for N in range(3, 18)),
                  'all_admissible_prefix_depths_fail_on_annulus17_controls')
            h = (len(word) - 7) // 6 if word.endswith('0000011') else None
            if h is not None:
                t = (x - 20) // 3**12
                check(x % 3**13 == 20 and t % 3 == 0
                      and (17 + 2**19 * t) % 3 == 2,
                      'old_fixed_prefix_inverse_rule_still_fails_on_joint_remainder')
                check(states[6*h][0] % 64 == 32
                      and states[6*h+6][0] % 2 == 1,
                      'joint_remainder_still_has_five_zeros_then_two_ones')
                if h >= 15:
                    check(all(value > x and slope >= stride for value, slope in states[1:]),
                          'inherited_finite_no_descent_holds_coefficientwise_on_joint_families')
            records.append({'word_length': len(word), 'ternary_unit': unit,
                            'h': h, 'source': x, 'source_period': stride,
                            'all_constructor_depths_fail': True,
                            'eventual_nonconvergence_claimed': False})
    DETAILS['annulus17_binary_intersections'] = records


def induction_scope_controls():
    orbit, current = [], 20
    while current not in orbit:
        orbit.append(current)
        current = T(current)
    check(orbit == [20, 10, 5, 8, 4, 2, 1] and current == 2,
          'the_single_base_has_the_explicit_finite_forward_orbit')
    check([x for x in range(1, 47) if x % 27 == 20] == [20] and 47 not in orbit,
          '47_has_no_smaller_same_set_direct_ancestor_from_the_single_base')
    check(v3(47 - 20) == 3 and forced_test(47, 3) is None,
          'global_constructor_failure_at47_has_no_nontermination_implication')
    DETAILS['finite_base_scope'] = {'base_orbit': orbit, 'first_nonbase_selected_member': 47,
                                   'general_two_arm_induction_ruled_out': False,
                                   'infinite_independently_convergent_base_family_ruled_out': False}


def main():
    prefix_controls()
    collapse_controls()
    annulus_and_binary_controls()
    induction_scope_controls()
    files = [HERE / 'EXACT_SOURCE_COVERAGE.md', Path(__file__).resolve(),
             COMPONENT / 'arithmetic/RECURSIVE_PREFIX_FAMILIES.md',
             ROOT / 'research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md',
             ROOT / 'research_directions/sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md']
    receipt = {'status': 'passed', 'assertions': sum(COUNTS.values()),
               'categories': dict(sorted(COUNTS.items())), 'details': DETAILS,
               'scope': {'ordinary_uniform_proofs_are_separate': True,
                         'EE_seed_and_stated_eligible_run_budget_only': True,
                         'full_all_eligible_r_constructor_classified': True,
                         'canonical_r_star_used_in_place_of_forced_run': False,
                         'exact_annulus17_excluded_for_this_constructor': True,
                         'arbitrary_finite_binary_intersections_proved': True,
                         'all_possible_smaller_source_mergers_excluded': False,
                         'finite_no_descent_prefix_implies_nonconvergence': False,
                         'universal_S_coverage_or_Collatz_proved': False,
                         'fresh_primary_literature_or_formal_replay': False},
               'sha256': {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in files}}
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': receipt['status'], 'assertions': receipt['assertions'],
                      'bindings': len(receipt['sha256']), 'deepest_annulus_excluded': 17}, sort_keys=True))


if __name__ == '__main__':
    main()
