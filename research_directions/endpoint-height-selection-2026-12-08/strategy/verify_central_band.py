#!/usr/bin/env python3
"""Exact base-source candidate controls; no actual terminal survivor claimed."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents
            if (parent / 'research_directions').is_dir())
COUNTS = Counter()


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    if value <= 0:
        raise ValueError('positive input required')
    return (value & -value).bit_length() - 1


def ceil_fraction(value):
    return -((-value.numerator) // value.denominator)


def rational(value):
    return {'numerator': str(value.numerator),
            'denominator': str(value.denominator)}


def main():
    j, r, L, p = 0, 4, 163, 16
    prefix = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
    check(r == 4 + (1 << 54) * j and L == 2 * 3 ** r + 1,
          'prescribed_base_source_and_actual_prefix')
    source_numerator = 3 ** (L + 2) + 13
    check(source_numerator % 128 == 0,
          'prescribed_base_source_and_actual_prefix')
    state, total, cofactor = source_numerator // 128, 0, 13
    check(state % 2 == 1, 'prescribed_base_source_and_actual_prefix')
    for index, expected in enumerate(prefix, start=1):
        value = 3 * state + 1
        letter = v2(value)
        check(letter == expected, 'prescribed_base_source_and_actual_prefix')
        cofactor = 3 * cofactor + (1 << (total + 7))
        total += letter
        state = value >> letter
        check((1 << (total + 7)) * state == 3 ** (L + index + 2) + cofactor,
              'full_source_cofactor_identity_on_actual_prefix')
        barrier = (3 ** (L + index + 2)).bit_length() - 1 - L - 7
        check(total <= barrier and state >= (1 << L) - 1,
              'original_target_guards_on_actual_prefix_only')
    check(total == 51 and len(prefix) == p,
          'prescribed_base_source_and_actual_prefix')
    x = state
    gamma_p = Fraction(3 ** (L + p + 2), 1 << (L + 7 + total))
    e_p = Fraction((1 << L) * cofactor, 3 ** (L + p + 2))
    check(gamma_p > 24 and e_p > 0,
          'exact_central_band_and_carry_corridor')
    check(x == gamma_p * ((1 << L) + e_p),
          'exact_central_band_and_carry_corridor')

    n = 17 * L // 8
    m = n - p
    endpoint_source = 3 ** (L + n + 2)
    s = endpoint_source.bit_length() - 1 - L - 7
    Q = 1 << (s + 7)
    terminal_precision = s + 8
    gamma = Fraction(endpoint_source, Q * (1 << L))
    lam = Fraction(3 ** m, 1 << (s - total))
    H = sum((Fraction(1 << ((3 ** (L + index + 2)).bit_length() - 1),
                      3 ** (L + index + 2))
             for index in range(p + 1, n)), Fraction(0))
    check((n, m, s) == (346, 330, 639),
          'exact_central_band_and_carry_corridor')
    check(1 < gamma < 2 and lam == gamma / gamma_p,
          'exact_central_band_and_carry_corridor')
    check(lam * x == gamma * ((1 << L) + e_p),
          'exact_central_band_and_carry_corridor')
    A = lam / 3 + gamma * H / 3
    a0 = 1 + lam
    c = 62 * gamma / 3
    band = A - c - a0
    w = band / 3
    lo = lam * x + a0 + w
    hi = lam * x + a0 + 2 * w
    eta = gamma * e_p + lam
    corridor_lo = e_p + (H - 62) / 9 + Fraction(2, 3) / gamma + Fraction(7, 9) / gamma_p
    corridor_hi = e_p + 2 * (H - 62) / 9 + Fraction(1, 3) / gamma + Fraction(5, 9) / gamma_p
    calibrated_lower = Fraction(7159 * m - 603159, 90000)
    check(w > 0 and hi - lo == w and 36 < w < 37,
          'exact_central_band_and_carry_corridor')
    check(w / gamma == (H - 62) / 9 - Fraction(1, 3) / gamma - Fraction(2, 9) / gamma_p,
          'exact_central_band_and_carry_corridor')
    check(lo / gamma - (1 << L) == corridor_lo,
          'exact_central_band_and_carry_corridor')
    check(hi / gamma - (1 << L) == corridor_hi,
          'exact_central_band_and_carry_corridor')
    check(corridor_hi - corridor_lo == w / gamma,
          'exact_central_band_and_carry_corridor')
    check(H >= Fraction(7159, 10000) * (m - 1) - Fraction(3, 5),
          'inherited_rotation_calibration_application_only')
    check((Fraction(7159, 10000) * (m - 1) - Fraction(3, 5) - 62) / 9
          + Fraction(1, 3) == calibrated_lower,
          'inherited_rotation_calibration_application_only')
    check(corridor_lo - e_p > calibrated_lower,
          'inherited_rotation_calibration_application_only')
    check(Q * (lo - 1) - endpoint_source == Q * (eta + w),
          'exact_shifted_cofactor_corridor')
    check(Q * (hi - 1) - endpoint_source == Q * (eta + 2 * w),
          'exact_shifted_cofactor_corridor')

    candidates = [Y for Y in range(ceil_fraction(lo), hi.numerator // hi.denominator + 1)
                  if Y % 6 in (1, 5)]
    offsets = [Y - candidates[0] for Y in candidates]
    check(offsets == [0, 2, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32],
          'candidate_enumeration_not_actual_endpoint_claims')
    check(len(candidates) == 12,
          'candidate_enumeration_not_actual_endpoint_claims')
    check(len(candidates) <= 2 * (w // 6) + 2,
          'candidate_count_upper_bound')
    check(w < gamma * H / 9 < Fraction(2 * (m - 1), 9),
          'candidate_count_upper_bound')
    check(len(candidates) < Fraction(2 * (m - 1), 27) + 2,
          'candidate_count_upper_bound')
    cofactors = {}
    for Y in candidates:
        required = Q * (Y - 1) - endpoint_source
        epsilon = Fraction(Y, 1) / gamma - (1 << L)
        check(lo <= Y <= hi and Y > (1 << L) - 1,
              'candidate_membership_and_original_target')
        check(corridor_lo <= epsilon <= corridor_hi and epsilon - e_p > calibrated_lower,
              'candidate_carry_corridor')
        check(required % 2 == 1 and required > 0,
              'candidate_shifted_cofactor_corridor')
        check(Q * (eta + w) <= required <= Q * (eta + 2 * w),
              'candidate_shifted_cofactor_corridor')
        check(required > Q * w,
              'candidate_shifted_cofactor_corridor')
        cofactors[Y] = required

    pair_count, minimum_bits = 0, terminal_precision + 1000
    for Y, other in combinations(candidates, 2):
        M, other_M = cofactors[Y], cofactors[other]
        difference = other - Y
        common = gcd(M, other_M)
        reduced = (M // common, other_M // common)
        check(common == gcd(M, difference) and common % 2 == 1,
              'candidate_pair_exact_gcd')
        check(2 * common <= difference <= w,
              'candidate_pair_parity_and_spacing')
        check(all(value > 2 * Q * w / difference for value in reduced),
              'candidate_pair_sharp_spacing_height')
        check(all(value > 2 * Q and value.bit_length() >= terminal_precision + 1
                  for value in reduced),
              'candidate_pair_terminal_precision_height')
        check(1 < Fraction(other_M, M) <= (eta + 2 * w) / (eta + w) < 2,
              'candidate_pair_real_closeness_despite_height')
        pair_count += 1
        minimum_bits = min(minimum_bits, *(value.bit_length() for value in reduced))
    check(pair_count == 66 and minimum_bits == s + 9 == 648,
          'candidate_pair_summary')

    # A proper subinterval retaining six of the twelve alternative labels.
    local_candidates = [Y for Y in candidates if Y <= candidates[0] + 14]
    subwidth = Fraction(14)
    check(len(local_candidates) == 6 and 0 < subwidth < w,
          'proper_subinterval_stronger_height')
    for Y, other in combinations(local_candidates, 2):
        M, other_M = cofactors[Y], cofactors[other]
        common = gcd(M, other_M)
        check(M // common > 2 * Q * w / subwidth
              and other_M // common > 2 * Q * w / subwidth > 2 * Q,
              'proper_subinterval_stronger_height')

    # Generic algebraic negative controls, deliberately not source trajectories.
    generic_Q, generic_E = 256, 3 ** 6
    generic = [generic_Q * (Y - 1) - generic_E for Y in (5, 7)]
    check(generic == [295, 807] and gcd(*generic) == 1
          and all(value > 0 and value % 2 == 1 for value in generic),
          'negative_control_missing_central_placement')
    check(min(generic) < 2 * generic_Q,
          'negative_control_missing_central_placement')
    generic_Q, generic_E = 128, 127
    generic_w, generic_eta = Fraction(1), Fraction(1, 128)
    generic = [generic_Q * (Y - 1) - generic_E for Y in (3, 4)]
    check(generic == [generic_Q * (generic_eta + generic_w),
                      generic_Q * (generic_eta + 2 * generic_w)]
          and gcd(*generic) == 1,
          'negative_control_missing_odd_endpoint')
    check(min(generic) < 2 * generic_Q and generic[0] == 129,
          'negative_control_missing_odd_endpoint')

    own_files = [HERE / 'CENTRAL_BAND_CANDIDATE_HEIGHT.md', Path(__file__)]
    if (HERE / 'report_fragment.tex').is_file():
        own_files.append(HERE / 'report_fragment.tex')
    dependencies = [
        ROOT / 'research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md',
        ROOT / 'research_directions/residual-prefix-suffix/PREFIX_SUFFIX_BRIDGES.md',
        ROOT / 'research_directions/entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md',
    ]
    receipt = {
        'status': 'passed',
        'assertions': sum(COUNTS.values()),
        'categories': dict(sorted(COUNTS.items())),
        'scope': {
            'actual_prescribed_source': {'j': j, 'r': r, 'L': L},
            'actual_prefix_length': p,
            'actual_prefix_total': total,
            'candidate_endpoint_count_is_not_actual_survivor_count': True,
            'actual_endpoint_at_n_not_asserted': True,
            'nonbase_trajectory_not_materialized': True,
            'generic_negative_controls_are_not_prescribed_sources': True,
            'rotation_calibration_is_inherited_not_reproved': True,
            'candidate_ratios_are_not_simultaneous_actual_rows': True,
        },
        'base_candidate_data': {
            'n': n, 'm': m, 'critical_total': s,
            'terminal_precision': terminal_precision,
            'band_width': rational(w),
            'band_width_strict_integer_bracket': [36, 37],
            'first_candidate': str(candidates[0]),
            'candidate_offsets': offsets,
            'candidate_pairs': pair_count,
            'minimum_reduced_coordinate_bitlength': minimum_bits,
            'proper_subinterval_width': 14,
            'proper_subinterval_candidates': len(local_candidates),
        },
        'sha256': {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in own_files + dependencies},
    }
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': receipt['status'], 'assertions': receipt['assertions'],
                      'candidate_count': len(candidates), 'candidate_pairs': pair_count,
                      'minimum_reduced_coordinate_bitlength': minimum_bits,
                      'bindings': len(receipt['sha256'])}))


if __name__ == '__main__':
    main()
