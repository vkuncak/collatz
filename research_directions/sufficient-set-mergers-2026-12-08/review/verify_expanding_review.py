#!/usr/bin/env python3
"""Independent targeted review of sufficient-set expanding-return claims."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import gcd, lcm
from pathlib import Path
import json
import re


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / 'research_directions').is_dir())
COMPONENT = ROOT / 'research_directions/sufficient-set-mergers-2026-12-08'
EXPANDING = COMPONENT / 'expanding'
COUNTS = Counter()
DETAILS = {}
FAMILIES = (
    (1, 7594, 38051, 'OEOOOEEEEOOEOEOOOOOO'),
    (1, 7767, 40211, 'OEOOOEEEEOOEOOOEOOOO'),
    (1, 11669, 39779, 'OEOOOEEOEEEOEOOOOOOO'),
    (1, 18435, 25955, 'OEOOEEEEOEOOEOOOOOOO'),
    (2, 10285, 22499, 'OEOOOEEEEOOEOEEOOEOOOOOOOO'),
)


def check(value, category):
    if not value:
        raise AssertionError(category)
    COUNTS[category] += 1


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def trajectory(x, length):
    values = [x]
    for _ in range(length):
        values.append(T(values[-1]))
    return values


def parity_cylinder(word):
    """Reconstruct the cylinder one binary digit at a time from actual T."""
    residue = 0
    for index, bit in enumerate(word):
        candidates = [residue, residue + 2**index]
        good = [x for x in candidates
                if trajectory(x, index)[-1] % 2 == bit]
        if len(good) != 1:
            raise AssertionError('binary parity cylinder is not unique')
        residue = good[0]
    return residue


def repeat_source(h):
    word = (1, 1, 1, 1, 0, 0) * h
    modulus = 2 ** len(word)
    residue = parity_cylinder(word)
    k0 = 0 if modulus == 1 else (residue - 20) * pow(27, -1, modulus) % modulus
    return 20 + 27 * k0, 27 * modulus, word


def repeat_controls():
    records = []
    for h in (0, 1, 2, 3, 4, 5, 6, 12):
        x0, stride, word = repeat_source(h)
        th = (15, 9, 2, 8)[h % 4]
        check(x0 == (27 * 64**h * th - 65) // 17,
              'binary_parity_reconstruction_matches_closed_CRT')
        check(stride == 27 * 64**h and 0 < x0 < stride,
              'least_positive_repeated_source_and_period')
        for u in (0, 7):
            x = x0 + stride * u
            states = trajectory(x, 6 * h)
            check(tuple(s % 2 for s in states[:-1]) == word,
                  'independent_actual_repeat_parities')
            check(states[-1] == (27 * 81**h * (th + 17 * u) - 65) // 17,
                  'independent_actual_repeat_endpoint')
            check(all((states[i] % 27 == 20) == (i % 6 == 0)
                      for i in range(len(states))),
                  'each_repeat_is_a_first_return_to_selected_set')
        exits = Counter()
        continuers = []
        for u in range(64):
            start = trajectory(x0 + stride * u, 6 * h)[-1]
            states = trajectory(start, 6)
            matching = 0
            for state, bit in zip(states, (1, 1, 1, 1, 0, 0)):
                if state % 2 != bit:
                    break
                matching += 1
            exits[matching] += 1
            if matching == 6:
                continuers.append(u)
        check([exits[j] for j in range(7)] == [32, 16, 8, 4, 2, 1, 1],
              'actual_next_word_partitions_all_64_lifts')
        a = (33, 7, 30, 56)[h % 4]
        check(continuers == [a] and x0 + stride * a == repeat_source(h + 1)[0],
              'unique_continuing_lift_is_exact_next_cylinder')
        records.append({'h': h, 'least_source': x0, 'source_stride': stride,
                        'actual_next_word_exit_counts': dict(sorted(exits.items())),
                        'continuing_lift': a})
    DETAILS['repeat_controls'] = records


def forward_progression(constant, slope, word):
    """Actual chronological guards for every nonnegative progression parameter."""
    for bit in word:
        if constant <= 0 or slope < 0 or constant % 2 != bit or slope % 2:
            return None
        if bit:
            constant, slope = (3 * constant + 1) // 2, 3 * slope // 2
        else:
            constant, slope = constant // 2, slope // 2
    return constant, slope


def family_controls():
    records = []
    for h, residue, c, inverse_word in FAMILIES:
        dyadic = 64**h
        source_modulus = 27 * 19683
        base = 20 + 27 * residue
        word = (1, 1, 1, 1, 0, 0) * h
        binary_residue = parity_cylinder(word)
        parameter = (binary_residue - base) * pow(source_modulus, -1, dyadic) % dyadic
        x0, xstep = base + source_modulus * parameter, source_modulus * dyadic
        y0, ystep = F(16384 * x0 - c, 19683), F(16384 * xstep, 19683)
        check(y0.denominator == ystep.denominator == 1,
              'all_five_complete_CRT_families_are_integral')
        y0, ystep = int(y0), int(ystep)
        check(y0 % 27 == 20 and ystep % 27 == 0 and 0 < y0 < x0
              and 0 < ystep < xstep,
              'all_five_complete_families_are_positive_smaller_selected_sources')
        source_end = forward_progression(x0, xstep, word)
        smaller_end = forward_progression(y0, ystep,
                                           tuple(int(letter == 'O') for letter in reversed(inverse_word)))
        check(source_end is not None and source_end == smaller_end,
              'both_complete_forward_words_have_identical_affine_checkpoint')
        membership_constant = 20 * 19683 - 20 * 16384 + c
        check(membership_constant % 27 == 0
              and membership_constant // 27 * pow(16384, -1, 19683) % 19683 == residue,
              'stated_index_residue_is_exact_same_set_condition')
        wrong_x = 20 + 27 * ((residue + 1) % 19683)
        check((16384 * wrong_x - c - 20 * 19683) % (27 * 19683) != 0,
              'adjacent_ternary_class_does_not_satisfy_this_family')
        records.append({'h': h, 'k_mod19683': residue, 'x0': x0, 'x_step': xstep,
                        'y0': y0, 'y_step': ystep,
                        'source_word_length': len(word), 'smaller_word_length': len(inverse_word),
                        'common_endpoint_constant': source_end[0],
                        'common_endpoint_slope': source_end[1]})
    first = records[0]
    check(forward_progression(first['y0'], first['y_step'],
                             tuple(int(c == 'O') for c in FAMILIES[0][3])) is None,
          'inverse_application_order_must_be_reversed_for_forward_word')
    DETAILS['five_independent_forward_certificates'] = records


def inverse_word(value, word):
    states = [F(value)]
    for letter in word:
        states.append(2 * states[-1] if letter == 'E' else (2 * states[-1] - 1) / 3)
    return states


def integrality_controls():
    words = [''.join(w) for length in range(1, 6) for w in product('EO', repeat=length)]
    total, integral_cases = 0, 0
    for z in (1, 2, 5, 20):
        valid = True
        for word in words:
            values = inverse_word(z, word)
            total += 1
            if values[-1].denominator == 1:
                integral_cases += 1
                valid &= all(v.denominator == 1 and v > 0 for v in values)
                for index, letter in enumerate(word):
                    predecessor = values[index + 1]
                    valid &= int(predecessor) % 2 == int(letter == 'O')
                    valid &= T(int(predecessor)) == values[index]
        check(valid, 'final_integrality_supplies_positive_actual_intermediate_predecessors')
    for z in (F(1, 3), F(2, 3), F(4, 9)):
        check(all(inverse_word(z, word)[-1].denominator != 1 for word in words),
              'a_nonintegral_power_of_three_denominator_cannot_disappear')
    check(inverse_word(-1, 'O')[-1] == -1,
          'positivity_hypothesis_is_needed_for_the_positive_predecessor_claim')
    check(inverse_word(F(1, 2), 'E')[-1] == 1,
          'denominator_persistence_is_specific_to_three_not_all_denominators')
    DETAILS['small_integrality_oracle'] = {'positive_word_cases': total,
                                         'cases_with_integral_final_value': integral_cases,
                                         'nonintegral_initial_states_checked': 3}


def independent_search(h, D):
    """Solve each complete inverse word in the original source variable."""
    x0, dx, _ = repeat_source(h)
    alpha = F(81**h, 64**h)
    beta = F(65 * (81**h - 64**h), 17 * 64**h)
    odd_cap = 4 * h + D
    even_cap = 2 * h + (3**D).bit_length() - 1 - D
    covered = bytearray(3**D)
    examined = 0
    for length in range(1, odd_cap + even_cap + 1):
        for word in product('EO', repeat=length):
            if word.count('O') > odd_cap or word.count('E') > even_cap:
                continue
            examined += 1
            rho, sigma = alpha, beta
            for letter in word:
                rho, sigma = 2 * rho, 2 * sigma
                if letter == 'O':
                    rho, sigma = rho / 3, (sigma - 1) / 3
            denominator = lcm(rho.denominator, sigma.denominator)
            a, b = int(rho * denominator), int(sigma * denominator)
            modulus = 27 * denominator
            coefficient, rhs = a * dx, 20 * denominator - a * x0 - b
            common = gcd(coefficient, modulus)
            if rhs % common:
                continue
            period = modulus // common
            u0 = 0 if period == 1 else rhs // common * pow(coefficient // common, -1, period) % period
            power, depth = period, 0
            while power % 3 == 0:
                power //= 3
                depth += 1
            if power != 1:
                raise AssertionError('unexpected nonternary residual modulus')
            if depth > D:
                continue
            sx, dsx = x0 + dx * u0, dx * period
            sy, dsy = rho * sx + sigma, rho * dsx
            if sy.denominator == 1 and dsy.denominator == 1 and 0 < sy < sx and dsy <= dsx:
                kr = ((sx - 20) // 27) % period
                for k in range(kr, 3**D, period):
                    covered[k] = 1
    return examined, covered


def finite_search_scope_controls():
    spec = spec_from_file_location('reviewed_expanding_module', EXPANDING / 'verify_expanding_returns.py')
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    records = []
    for h, D in ((0, 4), (1, 2)):
        examined, independent = independent_search(h, D)
        _, _, authored = module.search(h, D)
        check(independent == authored,
              'separate_original_source_congruence_oracle_matches_small_search')
        check(0 < sum(independent) < len(independent),
              'small_bounded_search_retains_unsolved_classes')
        records.append({'h': h, 'D': D, 'complete_words_examined': examined,
                        'covered_classes': sum(independent), 'total_classes': len(independent),
                        'coverage_sha256': sha256(independent).hexdigest()})
    for h in (0, 1, 4):
        for D in (0, 1, 3, 6):
            cap = 2 * h + (3**D).bit_length() - 1 - D
            bound_ok, equality_ok = True, True
            for a in range(4 * h + D + 1):
                for e in range(cap + 4):
                    ratio = F(2**(a + e) * 3**(4 * h), 64**h * 3**a)
                    if ratio <= 1:
                        bound_ok &= e <= cap
                    if ratio == 1:
                        equality_ok &= (a, e) == (4 * h, 2 * h)
            check(bound_ok, 'finite_even_step_cap_contains_every_possible_nonexpanding_slope')
            check(equality_ok, 'coefficient_equality_has_only_the_stated_prime_power_counts')
    DETAILS['independent_small_searches'] = records
    DETAILS['finite_search_scope'] = {'author_28_full_budget_runs_rerun': False,
                                      'arbitrary_repetition_plateau_inferred': False,
                                      'uncovered_class_has_no_other_merger_inferred': False}


def common_leftover_controls():
    records = []
    for h in (1, 2, 7, 19):
        modulus = 64**h
        target = parity_cylinder((1, 1, 1, 1, 0, 0) * h)
        t0 = (target - 20) * pow(531441, -1, modulus) % modulus
        x = 20 + 531441 * t0
        k = (x - 20) // 27
        w = (4 * x + 1) // 81
        check(4 * x + 1 == 81 * (1 + 26244 * t0) and w % 9 == 1,
              'common_leftover_has_exact_ternary_valuation_four_and_unit_one')
        check(4 * w % 9 != 7,
              'common_leftover_fails_entire_one_run_criterion')
        check(k % 19683 == 0 and k % 9 != 8 and k % 81 != 42
              and k % 48 != 4 and k % 19683 not in {r for _, r, _, _ in FAMILIES},
              'common_leftover_avoids_every_listed_fixed_merger_class')
        check(x % 2 == 1 and tuple(s % 2 for s in trajectory(x, 6 * h)[:-1])
              == (1, 1, 1, 1, 0, 0) * h,
              'common_leftover_is_an_actual_positive_repeated_start')
        check(gcd(531441, modulus) == 1 and (20 + 531441 * (t0 + modulus) - x)
              == 531441 * modulus,
              'common_leftover_CRT_class_has_an_infinite_positive_progression')
        records.append({'h': h, 'least_parameter_t': t0, 'parameter_period': modulus,
                        'source': x, 'ternary_unit_mod9': w % 9})
    DETAILS['common_unresolved_family'] = records


def main():
    repeat_controls()
    family_controls()
    integrality_controls()
    finite_search_scope_controls()
    common_leftover_controls()
    fragment = (EXPANDING / 'report_fragment.tex').read_bytes()
    check(not [(i, b) for i, b in enumerate(fragment) if b < 32 and b not in (9, 10, 13)],
          'reviewed_report_fragment_has_no_hidden_control_bytes')
    source_paths = re.findall(r'\\source\{([^}]+)\}', fragment.decode())
    check(bool(source_paths) and all('\\' not in p for p in source_paths),
          'reviewed_report_fragment_uses_raw_source_paths')
    primary = json.loads((EXPANDING / 'validation.json').read_text())
    verified = 0
    for relative, expected in primary['sha256'].items():
        path = ROOT / relative
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise AssertionError('primary receipt binding mismatch: ' + relative)
        verified += 1
    controls = {'status': 'passed', 'assertions': sum(COUNTS.values()),
                'categories': dict(sorted(COUNTS.items())), 'details': DETAILS,
                'primary_receipt_bindings_verified_separately': verified,
                'primary_assertions_not_counted_as_independent': primary['assertions']}
    (HERE / 'expanding_controls.json').write_text(json.dumps(controls, indent=2, sort_keys=True) + '\n')
    files = [EXPANDING / name for name in ('EXPANDING_RETURN_CYLINDERS.md',
                                           'verify_expanding_returns.py', 'report_fragment.tex', 'validation.json')]
    files += [COMPONENT / 'arithmetic/DYADIC_LIFTS_AND_RUN_FAMILY.md',
              COMPONENT / 'global/SUFFICIENT_SET_GLOBAL_BRIDGE.md',
              HERE / 'expanding_review.md', Path(__file__).resolve(), HERE / 'expanding_controls.json']
    review = {'status': 'accepted_with_stated_hypotheses',
              'independent_assertions': controls['assertions'],
              'primary_receipt_bindings_verified_separately': verified,
              'scope': {'ordinary_proof_review_completed': True,
                        'all_five_uniform_merger_cylinders_verified': True,
                        'two_independent_small_searches': True,
                        'all_28_primary_searches_independently_rerun': False,
                        'uniform_coverage_of_S_proved': False,
                        'external_peer_review': False,
                        'new_primary_PDF_visual_inspection_claimed_here': False,
                        'Collatz_proved': False},
              'sha256': {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in files}}
    (HERE / 'expanding_review.json').write_text(json.dumps(review, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': review['status'], 'independent_assertions': controls['assertions'],
                      'bindings': len(review['sha256']), 'primary_bindings_checked': verified,
                      'categories': controls['categories']}, sort_keys=True))


if __name__ == '__main__':
    main()
