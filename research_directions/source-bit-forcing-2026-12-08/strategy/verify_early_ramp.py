#!/usr/bin/env python3
"""Exact finite controls for the early-ramp source exclusion.

Uniform claims come from the written proof and inherited late-repetition
theorem, not from these checks. Nonbase sources are handled only by
exact finite modular exponentiation; their huge integers are not built.
"""
from collections import Counter
from fractions import Fraction
from math import factorial
from pathlib import Path
from random import Random
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
P = (4, 3, 3, 1, 4, 4, 5, 3, 3, 2, 2, 6, 5, 2, 3, 1)
WEIGHTS = (100304, 79648, 58048, 44592, 20652, 12821)
COUNTS = Counter()
DETAILS = {}


def check(condition, category):
    COUNTS[category] += 1
    if not condition:
        raise AssertionError((category, COUNTS[category]))


def v2(number):
    if number == 0:
        raise ValueError("No finite valuation at zero")
    number = abs(number)
    return (number & -number).bit_length() - 1


def prefix_offset(word):
    total = offset = 0
    for value in word:
        offset = 3 * offset + (1 << total)
        total += value
    return total, offset


SP, BP = prefix_offset(P)
CP = 13 * 3 ** len(P) + 128 * BP
DP = 5 * CP - (1 << 58)


def source_residue(parameter, bits):
    """z_j modulo 2^bits, without forming L_j or z_j."""
    modulus_bits = bits + 7
    modulus = 1 << modulus_bits
    exponent_modulus = 1 << (modulus_bits - 2)
    r = 4 + (1 << 54) * parameter
    exponent = (2 * pow(3, r, exponent_modulus) + 3) % exponent_modulus
    numerator = (pow(3, exponent, modulus) + 13) % modulus
    check(numerator % 128 == 0, 'modular_source_integrality')
    return numerator // 128


def source_at_p(parameter, bits):
    modulus = 1 << (SP + bits)
    numerator = (3 ** len(P) * source_residue(parameter, SP + bits) + BP) % modulus
    check(numerator % (1 << SP) == 0, 'modular_prefix_integrality')
    return numerator >> SP


def initial_three_run_inverse(length):
    """Solve 5 y_p(j)-1 = 0 mod 2^(3 length+1) bit by bit."""
    parameter = 0
    for bit in range(3 * length):
        modulus = 1 << (bit + 2)
        candidates = [parameter, parameter + (1 << bit)]
        hits = [candidate for candidate in candidates
                if (5 * source_at_p(candidate, bit + 2) - 1) % modulus == 0]
        check(len(hits) == 1, 'unique_source_run_refinement')
        parameter = hits[0]
    return parameter


def run_formula_controls():
    maximum = 0
    for start in range(1, 16384, 2):
        state, length = start, 0
        while v2(3 * state + 1) == 3:
            state = (3 * state + 1) // 8
            length += 1
        predicted = (v2(5 * start - 1) - 1) // 3
        check(length == predicted, 'terminal_oddness_run_formula')
        check((5 * state - 1) * 8 ** length == 3 ** length * (5 * start - 1),
              'affine_run_identity')
        maximum = max(maximum, length)
    # This boundary example would be overcounted if terminal oddness were omitted.
    check(v2(5 * 5 - 1) == 3 and v2(3 * 5 + 1) == 4,
          'terminal_oddness_boundary_control')
    DETAILS['small_odd_state_range'] = [1, 16383]
    DETAILS['maximum_run_in_small_state_control'] = maximum


def source_controls():
    L = 2 * 3 ** 4 + 1
    z = (3 ** (L + 2) + 13) // 128
    state = z
    for value in P:
        check(v2(3 * state + 1) == value, 'base_actual_prefix')
        state = (3 * state + 1) >> value
    check(state * (1 << 58) == 3 ** (L + len(P) + 2) + CP,
          'base_source_cofactor')
    check((5 * state - 1) * (1 << 58) == 5 * 3 ** (L + len(P) + 2) + DP,
          'base_source_cofactor')
    check(v2(3 * state + 1) == 2, 'base_next_actual_valuation')
    check(DP % 2 == 1 and SP == 51, 'fixed_source_constants')
    for bits in range(1, 151):
        check(source_residue(0, bits) == z % (1 << bits),
              'modular_source_vs_direct_base')
        check(source_at_p(0, bits) == state % (1 << bits),
              'modular_checkpoint_vs_direct_base')
    ramp_inverses = []
    previous = None
    for length in (1, 2, 4, 8, 16, 32):
        parameter = initial_three_run_inverse(length)
        bits = 3 * length + 1
        checkpoint = source_at_p(parameter, bits)
        check((5 * checkpoint - 1) % (1 << bits) == 0,
              'exact_source_run_congruence')
        # An independent recurrence verifies each compressed denominator and
        # the odd endpoint, consuming exactly three known bits per step.
        remaining = bits
        current = checkpoint
        for _ in range(length):
            check((3 * current + 1) % 16 == 8,
                  'exact_source_run_valuations')
            current = ((3 * current + 1) >> 3) % (1 << (remaining - 3))
            remaining -= 3
            check(current % 2 == 1, 'exact_source_run_terminal_oddness')
        if previous is not None:
            old_length, old_parameter = previous
            check(parameter % (1 << (3 * old_length)) == old_parameter,
                  'nested_source_run_inverses')
        previous = length, parameter
        ramp_inverses.append({'run_length': length, 'precision': 3 * length,
                              'canonical_parameter': str(parameter),
                              'parameter_bit_length': parameter.bit_length()})
    DETAILS['fixed_cofactors'] = {'B_P': str(BP), 'C_P': str(CP), 'D_P': str(DP)}
    DETAILS['base_next_valuation'] = 2
    DETAILS['exact_modular_source_run_controls'] = ramp_inverses


def elementary_controls():
    partial_e4 = sum((Fraction(4 ** k, factorial(k)) for k in range(11)), Fraction())
    check(partial_e4 > 53, 'ln53_rational_majorant')
    check(11 * (4 + 5) < 30 * (4 + 1), 'linear_run_majorant_base')
    check(30 - 11 > 0, 'linear_run_majorant_slope')
    check(3 ** 64 > 2 * 10 ** 18 * 65 + 35, 'exponential_linear_base')
    check(4 + (1 << 54) > 64, 'nonbase_source_cutoff')
    check(3 ** 64 > 104, 'ramp_precision_cutoff')
    for r in range(64, 1001):
        lower = 2 * 10 ** 18 * (r + 1) + 35
        following = 2 * 10 ** 18 * (r + 2) + 35
        check(3 * lower > following, 'exponential_linear_induction_control')
        check(19 * r - 25 > 0, 'linear_run_majorant_control')
    DETAILS['exponential_linear_cutoff'] = 64
    DETAILS['3_to_64'] = str(3 ** 64)
    DETAILS['cutoff_linear_comparator'] = str(2 * 10 ** 18 * 65 + 35)


def formal_ramp_controls():
    sampled = []
    for L in (3500, 3501, 6000, 6001, 12000):
        power = 3 ** (L + len(P) + 3)
        previous = 51
        for relative in range(1, L):
            barrier = power.bit_length() - 1 - L - 7
            total = min(51 + 3 * relative, barrier - 1)
            valuation = total - previous
            if barrier - total == 1:
                check(valuation in (2, 3), 'formal_ramp_final_join')
                check(Fraction(L, 4) - Fraction(33, 2) < relative,
                      'formal_ramp_length_lower_bound')
                check(relative < Fraction(3 * L, 7), 'formal_ramp_length_upper_bound')
                sampled.append({'formal_L': L, 'relative_hit': relative,
                                'initial_three_run': relative - 1,
                                'hit_valuation': valuation})
                break
            check(valuation == 3, 'formal_initial_three_run')
            previous = total
            power *= 3
        else:
            raise AssertionError('No formal ramp hit')
    DETAILS['formal_phase_controls_not_certified_sources'] = sampled


def block_charge(U, S, anchor, terminal):
    ell = terminal - anchor
    u = U[anchor] - S[terminal]
    sigma = U[terminal] - S[terminal]
    if U[anchor] - S[anchor] <= 7 and ell <= 3 and u + ell <= 4 and 0 <= sigma <= 5:
        return WEIGHTS[sigma]
    return 0


def final_charge_controls():
    rng = Random(2026120807)
    final_weights = Counter()
    for _ in range(5000):
        q = rng.randrange(1, 65)
        U, S = [rng.randrange(0, 15)], [0]
        for index in range(1, q + 1):
            U.append(U[-1] + rng.choice((1, 2)))
            S.append(S[-1] + rng.randrange(1, U[-1] - S[-1] + 1))
        # Original partition, with q+1 used only as the truncation sentinel.
        anchor = 0
        blocks = []
        while anchor <= q:
            crossing = next((i for i in range(anchor + 1, q + 1)
                             if S[i] > U[anchor]), q + 1)
            blocks.append((anchor, crossing, block_charge(U, S, anchor, crossing - 1)))
            anchor = crossing
        # Independent streaming count: only actual observed crossings are added.
        online_anchor, completed = 0, 0
        for index in range(1, q + 1):
            if S[index] > U[online_anchor]:
                completed += block_charge(U, S, online_anchor, index - 1)
                online_anchor = index
        final = block_charge(U, S, online_anchor, q)
        check(sum(weight for _, _, weight in blocks) == completed + final,
              'exact_completed_plus_final_charge')
        check(blocks[-1][:2] == (online_anchor, q + 1), 'final_block_boundary')
        check(final in (0,) + WEIGHTS, 'final_weight_range')
        final_weights[final] += 1
        for budget in (0, 100000, 512 * q, 1500 * q):
            check((sum(weight for _, _, weight in blocks) > budget)
                  == (completed > budget - final), 'exact_budget_failure_certificate')
    check(set(final_weights) == {0, *WEIGHTS}, 'all_final_weight_cases_covered')
    DETAILS['final_weight_control_counts'] = {str(k): v for k, v in sorted(final_weights.items())}


def main():
    run_formula_controls()
    source_controls()
    elementary_controls()
    formal_ramp_controls()
    final_charge_controls()
    sources = [
        HERE / 'EARLY_RAMP_SOURCE_EXCLUSION.md',
        HERE / 'verify_early_ramp.py',
        HERE / 'report_fragment.tex',
        ROOT / 'collatz_ordinal/parity_gap/arithmetic/RESULTS.md',
        ROOT / 'research_directions/bounded-entry-carry-2026-12-08/strategy/MARKED_FORMAL_FAMILY_AND_INJECTIVITY.md',
        ROOT / 'research_directions/bounded-entry-carry-2026-12-08/NEXT_SOURCE_TARGET.md',
    ]
    receipt = {
        'status': 'passed',
        'scope': 'Exact finite controls; uniform proof is in the written note and inherited theorems.',
        'research_parent': 'ce24e17e00c842717728ec060a246727d5655d84',
        'report_parent': '6dd2c79f97bd6cc985b8e41a6120b04640120529',
        'checks_by_category': dict(sorted(COUNTS.items())),
        'total_checks': sum(COUNTS.values()),
        'details': DETAILS,
        'sha256': {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in sources},
        'not_claimed': ['A new logarithmic-form theorem', 'A nonbase trajectory replay',
                        'The general shallow-charge bound', 'A proof of Collatz', 'A Lean replay'],
    }
    (HERE / 'validation.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': receipt['status'], 'total_checks': receipt['total_checks'],
                      'receipt': str((HERE / 'validation.json').relative_to(ROOT))}, sort_keys=True))


if __name__ == '__main__':
    main()
