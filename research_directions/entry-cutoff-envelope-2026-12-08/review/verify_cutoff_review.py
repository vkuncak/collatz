#!/usr/bin/env python3
"""Independent exact controls for review of the general-cutoff envelope.

These checks calibrate a mathematical review; they do not replace its
uniform proofs or establish an actual-source charge estimate.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LAMBDA = F(211, 19440)
COUNTS = Counter()


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError((category, COUNTS[category]))


@lru_cache(maxsize=None)
def A(length):
    return F(2, 3) * (F(1, 2 ** length) - F(1, 3 ** length))


def rho(cutoff):
    return (F(869, 9720) + F(1, 3 * 2 ** (cutoff + 1))) / cutoff


def floor_log2(value):
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if exponent >= 0:
        if value.numerator < (value.denominator << exponent):
            exponent -= 1
    elif (value.numerator << -exponent) < value.denominator:
        exponent -= 1
    return exponent


def scalar_controls():
    check((A(0), A(1), A(2)) == (F(0), F(1, 9), F(5, 54)), 'initial_scalar_values')
    check(rho(7) - LAMBDA == F(509, 241920) < F(1, 108), 'maximum_slope_difference')
    check(rho(8) - LAMBDA == F(401, 995328), 'cutoff_eight_constant')
    check((rho(8) - LAMBDA) * 276 - F(1, 9) == F(7, 82944) > 0,
          'cutoff_eight_long_endpoint')
    check(rho(9) == F(111637, 11197440) < LAMBDA, 'cutoff_nine_sign')
    check(rho(9) < F(1, 18), 'phase_compensation_hypothesis')
    for cutoff in range(7, 129):
        check(0 < rho(cutoff + 1) < rho(cutoff), 'rho_monotonicity_controls')
    for length in range(2, 257):
        second = A(length + 2) - 2 * A(length + 1) + A(length)
        check(second == F(1, 6 * 2 ** length) - F(8, 3 ** (length + 3)) > 0,
              'scalar_second_difference')
    for cutoff, delta, phase in product(
            (7, 8, 9, 10, 16, 64),
            (2, 3, 8, 9, 53, 54, 65, 276, 277, 300),
            (F(1, 2), F(2, 3), F(4, 5), F(1))):
        slope = rho(cutoff) - LAMBDA
        endpoint = max(phase / 9 + slope, phase * A(delta) + slope * delta)
        values = [phase * A(length) + slope * length for length in range(delta + 1)]
        check(max(values) == endpoint, 'exact_two_endpoint_maximum')
        if cutoff >= 9:
            check(values[1] == endpoint and all(value < values[1]
                  for index, value in enumerate(values) if index != 1),
                  'cutoff_nine_short_endpoint')
    # This rejects continuing the D7 long-endpoint formula at D9.
    slope = rho(9) - LAMBDA
    check(F(3, 4) * A(65) + 65 * slope < F(3, 4) / 9 + slope,
          'wrong_long_endpoint_negative_control')


def phase_controls():
    # For theta=j/64, rho*theta+2^(-theta)/9 <= 1/9 is equivalent
    # to 2^j * (1-9*rho*theta)^64 >= 1. This tests algebraic phases
    # exactly, with no floating logarithms or numerical tolerances.
    for cutoff in (9, 10, 16, 64):
        for j in range(65):
            complement = 1 - 9 * rho(cutoff) * F(j, 64)
            check(complement > 0 and (1 << j) * complement ** 64 >= 1,
                  'exact_fractional_phase_compensation')
    for exponent, difference in product((5, 18, 165, 181, 1000), (1, 2, 7, 29)):
        # Test the underlying floor decomposition without approximating kappa:
        # 2^(Uq-Up-d) / (3/2)^d = 2^(theta_p-theta_q).
        source_power, later_power = 3 ** exponent, 3 ** (exponent + difference)
        up, uq = source_power.bit_length() - 1, later_power.bit_length() - 1
        phase_ratio = F(source_power, 1 << up) / F(later_power, 1 << uq)
        direct = F(1 << (uq - up), 3 ** difference)
        check(phase_ratio == direct, 'exact_floor_phase_ratio')


def constants_controls():
    slope = F(3, 4) * (LAMBDA + rho(9) * F(24, 41))
    boundary = F(1, 9) + rho(9) - LAMBDA
    gap_slope = F(34703, 1800000) - slope - F(2100, 311040)
    gap_offset = F(12194703, 1800000) + boundary
    check(slope == F(319261, 25505280), 'depth_nine_upper_slope')
    check(boundary == F(1234261, 11197440), 'depth_nine_boundary')
    check(gap_slope == F(166643, 15940800000) > 0, 'depth_nine_gap_slope')
    check(gap_offset == F(48184418389, 6998400000), 'depth_nine_gap_offset')
    check(gap_slope * 658614 - gap_offset == F(276487, 286934400000) > 0,
          'depth_nine_positive_threshold')
    check(gap_slope * 658613 - gap_offset == -F(2723087, 286934400000) < 0,
          'depth_nine_previous_integer')
    check(F(100304, 48) == F(6269, 3) < 2100, 'depth_nine_count_implication')
    check((F(34703, 1800000) - slope) * 311040 == F(107791643, 51250) > 2103,
          'depth_nine_asymptotic_allowance')
    check(17 * (2 * 3 ** 12 + 1) // 8 - 16 == 2258610 > 658614,
          'nonbase_size_comparison')
    check(4 + 2 ** 54 > 12, 'nonbase_size_comparison')
    check(F(2 * 3 ** 64 + 1 - 18 - 59, 2) == 3 ** 64 - 38 > 64,
          'depth_nine_inverse_precision')


def vocabulary_controls():
    words = {word for length in range(4)
             for word in product(range(1, 10), repeat=length) if sum(word) <= 9}
    check(len(words) == sum(comb(9, length) for length in range(4)) == 130,
          'coarse_internal_vocabulary')
    full_words = {word + (crossing,) for word in words for crossing in range(1, 8)}
    check(len(full_words) == 910, 'coarse_complete_vocabulary')
    check(max(map(sum, full_words)) == 16, 'coarse_complete_bit_budget')
    points = {F(1), F(2)}
    for length in range(1, 5):
        for exponent in range(10):
            point = F(2 ** exponent, 3 ** length)
            if 1 < point < 2:
                points.add(point)
    points = sorted(points)
    phases = points[:-1] + [(left + right) / 2 for left, right in zip(points, points[1:])]
    found_total_sixteen = False
    for phase in phases:
        h = [floor_log2(phase * 3 ** length) for length in range(5)]
        for entry, word in product(range(10), words):
            length = len(word)
            undershoot = entry - sum(word)
            if undershoot < 0 or undershoot + length > 4 or h[length] + undershoot > 5:
                continue
            for crossing in range(undershoot + 1, undershoot + h[length + 1] + 1):
                complete = word + (crossing,)
                check(crossing <= 7 and sum(complete) <= 16 and complete in full_words,
                      'charged_guarded_word_inside_coarse_dictionary')
                found_total_sixteen |= sum(complete) == 16
    check(found_total_sixteen, 'sixteen_bit_formal_boundary_attained')


def main():
    scalar_controls()
    phase_controls()
    constants_controls()
    vocabulary_controls()
    receipt = {
        'status': 'passed',
        'reviewer': 'parallel_source_strategy_workstream',
        'assertions': sum(COUNTS.values()),
        'categories': dict(sorted(COUNTS.items())),
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': [
            'Independent exact controls supporting an ordinary mathematical review.',
            'The 910-word count is a coarse vocabulary upper bound, not an exact actual-source language.',
            'Phase-word controls are formal and do not assert source reachability.',
            'The conditional shallow-source weight premise remains unproved.',
            'No historical suite, nonbase full trajectory, Lean replay, or external peer review.'
        ]
    }
    (HERE / 'controls.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'assertions': receipt['assertions']}, sort_keys=True))


if __name__ == '__main__':
    main()
