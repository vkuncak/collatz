#!/usr/bin/env python3
"""Independent combined-scope and boundary controls for residual mergers."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
COMPONENT = HERE.parent
ROOT = next(p for p in HERE.parents if (p / 'research_directions').is_dir())
COUNTS = Counter()
DETAILS = {}
PREFIX = 'OEOOOEEEOEOEOOEEEOE'


def check(value, category):
    if not value:
        raise AssertionError(category)
    COUNTS[category] += 1


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def parity_residue(word):
    """One-bit lifting from actual iterates, not the author's affine constant."""
    residue = 0
    for index, bit in enumerate(word):
        choices = []
        for x in (residue, residue + 2**index):
            z = x
            for _ in range(index):
                z = T(z)
            if z % 2 == int(bit):
                choices.append(x)
        if len(choices) != 1:
            raise AssertionError('nonunique parity lift')
        residue = choices[0]
    return residue


def cylinder(N, word):
    modulus = 2**len(word)
    parameter = (parity_residue(word) - 20) * pow(3**N, -1, modulus) % modulus
    return 20 + 3**N * parameter, 3**N * modulus


def forward_progression(base, slope, word):
    states = [(base, slope)]
    for bit in word:
        if base <= 0 or base % 2 != int(bit) or slope % 2:
            raise AssertionError('whole forward progression guard')
        if bit == '1':
            base, slope = (3 * base + 1) // 2, 3 * slope // 2
        else:
            base, slope = base // 2, slope // 2
        states.append((base, slope))
    return states


def inverse_affine(word):
    slope, offset = F(1), F(0)
    for bit in word:
        slope, offset = 2 * slope, 2 * offset
        if bit == 'O':
            slope, offset = slope / 3, (offset - 1) / 3
    return slope, offset


def depth_scope_controls():
    members, tested = 0, 0
    for length in range(8):
        valid = True
        for letters in product('EO', repeat=length):
            word = ''.join(letters)
            a, b = inverse_affine(word)
            base = 20 * a + b
            tested += 1
            if base.denominator == 1 and base > 0 and int(base) % 27 == 20:
                members += 1
                N = word.count('O') + 3
                dx, dy = 3**N, a * 3**N
                valid &= a >= 1 and b <= 0 and base >= 20
                valid &= dy.denominator == 1 and int(dy) % 27 == 0 and dy >= dx
        check(valid, 'direct_ancestor_barrier_retains_same_set_and_odd_count')
    for even_count in (18, 36):
        a, b = inverse_affine('E' * even_count)
        check(20 * a % 27 == 20 and a > 1 and b == 0,
              'direct_barrier_does_not_require_an_even_step_cap')
    N = 13
    xb, xs = 20 + 256 * 3**N, 256 * 3**N
    yb, ys = 20 + 192 * 3**N, 192 * 3**N
    check(forward_progression(xb, xs, '00100010')[-1]
          == forward_progression(yb, ys, '001000')[-1],
          'fixed_two_arm_control_has_an_actual_common_checkpoint')
    check(0 < yb < xb and 0 < ys < xs and xb % 3**N == 20
          and yb % 27 == 20 and xb % 64 == 20,
          'two_arm_control_is_smaller_same_set_but_outside_repeated_cylinder')
    check((2 * (20 + 3**12) - 1) // 3 % 27 != 20,
          'automatic_predecessor_cannot_drop_same_set_hypothesis')
    DETAILS['direct_scope'] = {'finite_words_examined': tested,
                               'words_ending_in_S_at_20': members,
                               'unrestricted_even_counts_checked': [18, 36],
                               'barrier_for_general_two_arm_mergers_claimed': False}


def inverse_family_controls():
    examples = []
    for r in (9, 12, 20, 60):
        beta = 7 * pow(2, -r, 9) % 9
        modulus = 3**r
        t = (3**(r - 2) * beta - 17) * pow(2**19, -1, modulus) % modulus
        w = (17 + 2**19 * t) // 3**(r - 2)
        x, dx = 20 + 3**12 * t, 3**(12 + r)
        y, dy = 3 * 2**r * w - 1, 27 * 2**(19 + r)
        inverse = PREFIX + 'O' * r
        forward = ''.join('1' if c == 'O' else '0' for c in reversed(inverse))
        check(forward_progression(y, dy, forward)[-1] == (x, dx),
              'entire_new_inverse_family_verified_in_forward_orientation')
        check(x % 3**12 == 20 and y % 27 == 20 and dy % 27 == 0
              and 0 < y < x and 0 < dy < dx,
              'new_family_has_strict_size_and_both_source_memberships')
        a, b = inverse_affine(inverse)
        check(a == F(2**(19 + r), 3**(9 + r))
              and b == -F(1451263 * 2**r + 3**(9 + r), 3**(9 + r))
              and 0 < a < 1 and b < 0,
              'negative_offset_is_retained_in_the_uniform_size_formula')
        check(w % 3 != 0 and pow(2, r, 9) * w % 9 == 7
              and 17 + 2**19 * t == 3**(r - 2) * w,
              'full_valuation_and_unit_condition_is_retained')
        check(inverse.count('O') > 12 - 3,
              'positive_direct_family_respects_odd_depth_barrier')
        examples.append({'r': r, 't': t, 'x': x, 'y': y,
                         'source_period': dx, 'target_period': dy})
    r, t = 8, 383
    x = 20 + 3**12 * t
    w = (17 + 2**19 * t) // 3**6
    y = 3 * 2**8 * w - 1
    check((x, y) == (203541923, 211544831) and y > x
          and pow(2, r, 9) * w % 9 == 7,
          'one_shorter_odd_run_satisfies_membership_but_fails_size')
    DETAILS['independent_inverse_families'] = examples


def exit_residue(word):
    z = 20
    for bit in word:
        z = ((3 * z + 1) if bit == '1' else z) * 14 % 27
    return z


def exit_and_budget_controls():
    check(2**336 < 81**53 < 68 * 2**330,
          'fixed_18_failure_and_offset_aware_52_budget_are_consistent')
    check(81**3 > 2**19 and 3**60 > 2**95,
          'exact_remaining_length_and_finite_prefix_constants')
    corrections = {}
    for bits in product('01', repeat=6):
        word = ''.join(bits)
        if word == '111100':
            continue
        matches = [d for d in range(4, 22) if 20 * pow(2, d, 27) % 27 == exit_residue(word)]
        check(len(matches) == 1, 'all_63_exit_residues_have_one_allowed_correction')
        corrections[word] = matches[0]
    low = min(corrections, key=lambda w: corrections[w])
    high = max(corrections, key=lambda w: corrections[w])
    records = []
    for N, h, word in ((3, 1, '000001'), (12, 52, low), (13, 53, high)):
        j = (h + 51) // 52
        k = 18 * j + corrections[word]
        complete = '111100' * h + word + '0' * k
        x, dx = cylinder(N, complete)
        states = forward_progression(x, dx, complete)
        y, dy = states[-1]
        check(x % 3**N == 20 and y % 27 == 20 and dy % 27 == 0
              and 0 < y < x and 0 < dy < dx,
              'whole_post_exit_refinement_descends_below_original_source')
        prefix = '111100' * h + word
        base, stride = cylinder(N, prefix)
        z, dz = forward_progression(base, stride, prefix)[-1]
        lift = -z * pow(dz, -1, 2**k) % 2**k
        check(x == base + stride * lift and dx == stride * 2**k
              and (z + dz * ((lift + 1) % 2**k)) % 2**k != 0,
              'covered_binary_refinement_is_proper_and_not_the_whole_exit')
        check(81**h < 2**(6 * h + 6 + k) and 6 + k >= h // 3 + 1,
              'positive_forward_rule_respects_remaining_length_lower_bound')
        records.append({'N': N, 'h': h, 'exit': word, 'k': k,
                        'source_bits': x.bit_length(), 'target_bits': y.bit_length()})
    for h in (52, 53):
        word = '111100' * h + '0' * 18
        x, dx = cylinder(12, word)
        y, dy = forward_progression(x, dx, word)[-1]
        check((y < x and dy < dx) if h == 52 else (y > x and dy > dx),
              'fixed_18_rule_changes_at_the_actual_52_53_boundary')
    for h in (1, 2, 3, 14, 15, 52, 53):
        check(F(81**h, 64**h) > 2**(h // 3),
              'integer_arm_lower_bound_keeps_strict_and_small_h_cases')
    leading = sum((F(1, 2**d) for d in corrections.values()), F(0)) / 63
    check(0 < leading < 1 and leading / 2**36 == (leading / 2**18) / 2**18,
          'finite_congruence_density_is_for_refinements_only_and_shrinks')
    DETAILS['post_exit_boundary_cases'] = records
    DETAILS['refinement_density'] = {'leading': str(leading),
                                     'factor': '2^(-18 ceil(h/52))',
                                     'whole_exit_cover_claimed': False}


def common_remainder_controls():
    records = []
    for h in (1, 14, 15, 53):
        word = '111100' * h + '0000011'
        x, dx = cylinder(13, word)
        states = forward_progression(x, dx, word)
        t, dt = (x - 20) // 3**12, dx // 3**12
        check(x % 3**13 == 20 and t % 3 == dt % 3 == 0
              and (17 + 2**19 * t) % 3 == 2,
              'common_remainder_excludes_the_new_inverse_family_on_whole_progression')
        z = states[6 * h][0]
        check(z % 64 == 32 and states[6 * h + 5][0] % 2 == 1
              and states[6 * h + 6][0] % 2 == 1,
              'exact_five_halvings_and_two_odd_steps_exclude_both_even_run_rules')
        if h >= 15:
            check(all(value > x and slope >= dx for value, slope in states[1:]),
                  'common_remainder_stays_above_own_source_through_the_full_finite_prefix')
            check(F(81**h, 64**h) > 32,
                  'finite_no_descent_prefix_has_the_required_growth_margin')
        if h == 14:
            value, slope = states[6 * h + 5]
            check(value < x and slope < dx,
                  'h14_negative_control_prevents_extending_the_no_descent_claim')
        records.append({'h': h, 'source': x, 'source_period': dx,
                        'prefix_length': len(word), 'proved_no_descent_for_whole_progression': h >= 15,
                        'other_mergers_or_eventual_descent_excluded': False})
    DETAILS['common_remainder'] = records


def main():
    depth_scope_controls()
    inverse_family_controls()
    exit_and_budget_controls()
    common_remainder_controls()
    fragments = [COMPONENT / d / 'report_fragment.tex' for d in ('arithmetic', 'dynamics')]
    fragments.append(COMPONENT / 'progress_fragment.tex')
    for path in fragments:
        data = path.read_bytes()
        check(not [(i, b) for i, b in enumerate(data) if b < 32 and b not in (9, 10, 13)],
              'reviewed_fragments_have_no_hidden_control_bytes')
        refs = re.findall(r'\\source\{([^}]+)\}', data.decode())
        check(bool(refs) and all('\\' not in r and (ROOT / r).is_file() for r in refs),
              'reviewed_source_paths_are_raw_and_resolve')
    primary_checks = 0
    for subdirectory in ('arithmetic', 'dynamics'):
        receipt = json.loads((COMPONENT / subdirectory / 'validation.json').read_text())
        for relative, expected in receipt['sha256'].items():
            if sha256((ROOT / relative).read_bytes()).hexdigest() != expected:
                raise AssertionError('authored receipt binding mismatch: ' + relative)
            primary_checks += 1
    controls = {'status': 'passed', 'assertions': sum(COUNTS.values()),
                'categories': dict(sorted(COUNTS.items())), 'details': DETAILS,
                'primary_bindings_verified_separately': primary_checks,
                'authored_assertions_counted_as_independent': False}
    (HERE / 'global_controls.json').write_text(json.dumps(controls, indent=2, sort_keys=True) + '\n')
    names = ('README.md', 'PROVENANCE.md', 'NEXT_SOURCE_STEP.md', 'progress_fragment.tex',
             'arithmetic/RESIDUAL_INVERSE_FAMILY.md', 'arithmetic/verify_residual_inverse.py',
             'arithmetic/report_fragment.tex', 'arithmetic/validation.json',
             'dynamics/POST_EXIT_RETURN_CYLINDERS.md', 'dynamics/verify_post_exit_returns.py',
             'dynamics/report_fragment.tex', 'dynamics/validation.json',
             'review/global_review.md', 'review/global_review.py', 'review/global_controls.json')
    review = {'status': 'accepted_with_stated_hypotheses',
              'independent_assertions': controls['assertions'],
              'primary_bindings_verified_separately': primary_checks,
              'scope': {'combined_ordinary_proof_review': True,
                        'root_synthesis_scope_review': True,
                        'all_primary_suites_independently_rerun': False,
                        'direct_ancestor_barrier_applied_to_general_two_arm_mergers': False,
                        'whole_exit_class_coverage_claimed': False,
                        'finite_prefix_non_descent_treated_as_nonconvergence': False,
                        'external_peer_review_or_formal_verification': False,
                        'universal_smaller_S_coverage_proved': False},
              'sha256': {str((COMPONENT / name).relative_to(ROOT)):
                         sha256((COMPONENT / name).read_bytes()).hexdigest() for name in names}}
    (HERE / 'global_review.json').write_text(json.dumps(review, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': review['status'], 'independent_assertions': controls['assertions'],
                      'bindings': len(review['sha256']), 'primary_bindings_checked': primary_checks}, sort_keys=True))


if __name__ == '__main__':
    main()
