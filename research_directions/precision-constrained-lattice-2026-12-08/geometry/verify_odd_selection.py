#!/usr/bin/env python3
"""Exact controls for short vectors, odd coefficients and retained precision.

Free residue examples below are not prescribed-source high-charge words.
Large exponent-pattern controls use modular powers only.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()
DETAILS = {}
C = 1672036692832000


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if not value:
        raise ValueError('zero has no finite dyadic valuation')
    value = abs(value)
    return (value & -value).bit_length() - 1


def height(a, d):
    common = gcd(a, d)
    return max(2, (abs(a) // common).bit_length(),
               (abs(d) // common).bit_length())


def pigeonhole(exponent, precision):
    modulus = 1 << precision
    count = 1 << (precision // 2)
    width = 1 << ((precision + 1) // 2)
    bins = {}
    for index in range(count + 1):
        residue = index * exponent % modulus
        cell = residue // width
        if cell in bins:
            earlier, previous = bins[cell]
            return index - earlier, previous - residue
        bins[cell] = index, residue
    raise AssertionError('pigeonhole construction failed')


def balanced(value, modulus):
    residue = value % modulus
    return residue if residue < modulus // 2 else residue - modulus


def pigeonhole_controls():
    cases, odd_cases, even_cases = 0, 0, 0
    for precision in range(2, 13):
        modulus = 1 << precision
        examples = {1, 3, modulus - 1, modulus // 2 + 1,
                    pow(3, precision, modulus), pow(3, 2 * precision + 1, modulus)}
        for source in sorted(examples):
            cases += 1
            a, d = pigeonhole(source, precision)
            lower_half, upper_half = precision // 2, (precision + 1) // 2
            check(1 <= a <= 1 << lower_half and 0 < abs(d) < 1 << upper_half,
                  'integer_pigeonhole_radius_and_nonzero_coordinates')
            check((a * source + d) % modulus == 0, 'pigeonhole_source_congruence')
            lost = v2(a)
            check(v2(d) == lost < precision, 'equal_coordinate_dyadic_factors')
            odd_a, odd_d = a >> lost, d >> lost
            retained = precision - lost
            check(odd_a % 2 == odd_d % 2 == 1
                  and (odd_a * source + odd_d) % (1 << retained) == 0,
                  'even_reduction_retains_only_the_lower_precision')
            check(retained >= upper_half
                  and height(odd_a, odd_d) <= max(2, upper_half - lost),
                  'pigeonhole_rounding_after_dyadic_reduction')
            common = gcd(odd_a, odd_d)
            check(common % 2 == 1
                  and (odd_a // common * source + odd_d // common) % (1 << retained) == 0,
                  'odd_common_factor_reduction_preserves_precision')
            if a % 2:
                odd_cases += 1
                check(height(a, d) <= max(2, upper_half),
                      'odd_pigeonhole_pair_height_bound')
            else:
                even_cases += 1
    check(odd_cases > 0 and even_cases > 0, 'both_pigeonhole_parities_occur')
    a, d = pigeonhole(1, 8)
    check((a, d) == (1, -1) and a + d == 0,
          'generic_pigeonhole_congruence_can_be_an_exact_zero')
    DETAILS['pigeonhole'] = {'cases': cases, 'odd_pairs': odd_cases,
                            'even_pairs': even_cases, 'precision_range': [2, 12],
                            'scope': 'Free odd residues, not actual source endpoint combinations.'}


def sharp_odd_norm_controls():
    summaries = []
    for precision in range(3, 10):
        modulus = 1 << precision
        quarter = modulus // 4
        worst = 0
        for source in range(1, modulus, 2):
            candidates = [(max(a, abs(d)), a, d)
                          for a in range(1, quarter + 2, 2)
                          for d in [-balanced(a * source, modulus)]]
            norm, a, d = min(candidates)
            check(norm <= quarter + 1 and a % 2 == d % 2 == 1,
                  'universal_odd_pair_norm_bound_bounded_exhaustion')
            check(gcd(a, d) == 1 and (a * source + d) % modulus == 0,
                  'least_odd_pair_is_primitive_and_valid')
            check(height(a, d) <= precision - 1,
                  'universal_reduced_odd_bit_height_bound')
            worst = max(worst, norm)
        check(worst == quarter + 1, 'sharp_worst_odd_norm_bounded_exhaustion')
        summaries.append({'precision': precision, 'odd_residues': modulus // 2,
                          'maximum_of_minimum_norms': worst})
    for precision in range(3, 51):
        modulus = 1 << precision
        quarter = modulus // 4
        source = modulus // 2 + 1
        a, d = quarter - 1, quarter + 1
        check((a * source + d) % modulus == 0 and gcd(a, d) == 1,
              'sharp_parity_obstruction_attaining_pair')
        check(max(a, d) == quarter + 1 and height(a, d) == precision - 1,
              'sharp_parity_obstruction_reduced_height')
        check((2 * source - 2) % modulus == 0
              and v2(2 * source - 2) == precision
              and v2(source - 1) == precision - 1,
              'tiny_even_vector_loses_exactly_one_precision_bit')
    DETAILS['odd_norm'] = {'exhaustive_small_moduli': summaries,
                           'counterexample_precisions': [3, 50],
                           'scope': 'Arbitrary odd residues; not a high-charge source counterexample.'}


def exponential_residue_scope_controls():
    for precision in range(4, 61):
        modulus = 1 << precision
        exponent = 1 << (precision - 3)
        check(pow(3, exponent, modulus) == modulus // 2 + 1,
              'parity_obstruction_is_a_modular_power_at_exponential_exponent')
        check(v2(exponent) == precision - 3 and exponent.bit_length() == precision - 2,
              'parity_example_has_precision_logarithmic_in_its_exponent')
    check(pow(3, 1, 8) == 3 and pow(3, 2, 8) == 1
          and (1 << (3 - 1)) + 1 == 5,
          'small_precision_three_exception_to_power_of_three_example')
    DETAILS['exponential_scope'] = {
        'precision_range': [4, 60],
        'method': 'Modular exponentiation only; no full 3^(2^(B-3)) was materialized.',
        'scope': 'The realizing exponent is at least 2^(B-3), outside the shallow B proportional to R regime.'}


def retained_cut_controls():
    check(3 ** 5 < 1 << 8 and 3 ** 12 > 1 << 19,
          'elementary_rational_logarithm_brackets')
    for L in (163, 164, 1000, 2 * 3 ** 18 + 1, 10 ** 40):
        n = 17 * L // 8
        q = 16 + 3 * (n - 16) // 4
        check(q <= F(51, 32) * L + 4, 'retained_cut_integer_floor_bound')
        upper = F(63, 20) * L + F(58, 5)
        lower = F(19, 6) * (L + 18)
        check(lower - upper == F(L, 60) + F(227, 5) > 0,
              'strict_nonvanishing_margin_identity')
    # Only the manageable base exponent is materialized. The bound concerns
    # the retained cut, not an assertion of future actual guards at that cut.
    L = 163
    q = 16 + 3 * (17 * L // 8 - 16) // 4
    cap = (3 ** (L + q + 2)).bit_length() - 1 - L + 1
    for anchor in (16, 207, q):
        exponent = L + anchor + 2
        source = 3 ** exponent
        for precision in (59, cap - 1, cap):
            radius = 1 << ((precision + 1) // 2)
            check(radius < source,
                  'base_source_power_exceeds_every_pigeonhole_denominator_radius')
            check(height(1, -source) > exponent
                  and abs(-source) > radius,
                  'exact_zero_pair_lies_outside_the_pigeonhole_box')
    # Shallow B >= P_0 > R/2+9 cannot have R >= 2^(B-3).
    for exponent in (181, 372, 1000, 10000):
        first_precision = exponent // 2 + 10
        check((1 << (first_precision - 3)) > exponent,
              'free_parity_residue_excluded_at_shallow_source_precision_scale')
    DETAILS['source_cut'] = {
        'base_L': L, 'declared_cut': q, 'formal_guard_precision_cap': cap,
        'scope': 'Exact horizon bound and base power comparisons only; no assertion of base guards through q.'}


def certificate_threshold_controls():
    check(C == 2 * 22000 * 41 ** 6 * 8, 'inherited_certificate_integer_constant')
    for source_r in (4, 18, 4 + (1 << 54)):
        for allowed_height in (2, 3, 20):
            threshold = C * allowed_height * (source_r + 2)
            check(threshold // (C * (source_r + 2)) == allowed_height
                  and (threshold - 1) // (C * (source_r + 2)) == allowed_height - 1,
                  'exact_short_box_height_threshold_rounding')


def main():
    pigeonhole_controls()
    sharp_odd_norm_controls()
    exponential_residue_scope_controls()
    retained_cut_controls()
    certificate_threshold_controls()
    paths = [HERE / 'ODD_COEFFICIENT_SELECTION.md', Path(__file__).resolve(),
             HERE / 'report_fragment.tex',
             ROOT / 'research_directions/source-cofactor-relations-2026-12-08/NEXT_SOURCE_STEP.md',
             ROOT / 'research_directions/source-cofactor-relations-2026-12-08/arithmetic/SMALL_COMBINATION_CERTIFICATE.md']
    receipt = {
        'status': 'passed', 'assertions': sum(COUNTS.values()),
        'categories': dict(sorted(COUNTS.items())), 'details': DETAILS,
        'sha256': {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths},
        'scope': [
            'Uniform results have ordinary proofs; finite controls do not establish them by sampling.',
            'The sharp parity counterexample is a free residue, not a prescribed-source high-charge trajectory.',
            'The parallel weighted-lattice equality is a separate input, not proved or replayed by this checker.',
            'No charge upper bound, certificate construction from charge, full nonbase source, historical-suite or Lean replay, or external peer review.'
        ]}
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': receipt['assertions'],
                      'bindings': len(paths)}, sort_keys=True))


if __name__ == '__main__':
    main()
