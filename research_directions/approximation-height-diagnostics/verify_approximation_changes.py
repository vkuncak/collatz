#!/usr/bin/env python3
"""Exact finite controls for APPROXIMATION_CHANGES.md; not a Collatz proof."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
COUNTS = Counter()
CENTERS = (Fraction(1), Fraction(5), Fraction(7), Fraction(5, 3))


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def vp(value, prime):
    value = abs(value)
    assert isinstance(value, int) and value
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def odd_step(y):
    assert y > 0 and y % 2
    t = 3 * y + 1
    a = vp(t, 2)
    return a, t >> a


def phase(source, i, total, offset, state, center):
    u, d = center.numerator, center.denominator
    shift = d * state + u
    e, v = vp(shift, 2), vp(shift, 3)
    tau = min(i, v)
    cofactor = shift // (2 ** e * 3 ** v)
    raw = d * offset + u * 2 ** total
    R = Fraction(raw, d * 3 ** i)
    P, D = R.numerator, R.denominator
    precision = total + e
    intrinsic = (P + source * D) // 2 ** precision
    check(D == d * 3 ** (i - tau), 'reduced_denominator')
    check(P == raw // 3 ** tau and raw % 3 ** tau == 0, 'reduced_numerator')
    check(P + source * D == 2 ** total * shift // 3 ** tau,
          'cleared_source_error')
    check(vp(P + source * D, 2) == precision, 'exact_source_precision')
    check(intrinsic == 3 ** (v - tau) * cofactor,
          'intrinsic_error_cofactor')
    check(gcd(cofactor, 6) == 1 and gcd(P, D) == 1 and gcd(intrinsic, D) == 1,
          'primitive_coprimality')
    check(2 ** precision * intrinsic == P + source * D,
          'exact_source_height_cost')
    if center == Fraction(5, 3):
        check(v == 0 and D == 3 ** (i + 1), 'denominator_three_center')
    return dict(source=source, i=i, total=total, state=state, center=center,
                u=u, d=d, shift=shift, e=e, v=v, tau=tau, h=cofactor,
                R=R, P=P, D=D, E=precision, intrinsic=intrinsic)


def transition(left, right, a):
    d, u = left['d'], left['u']
    dp, up = right['d'], right['u']
    delta = d * dp - 3 * u * dp + 2 ** a * up * d
    cross = right['P'] * left['D'] - left['P'] * right['D']
    i, total = left['i'], left['total']
    check(2 ** a * d * right['shift'] == 3 * dp * left['shift'] + delta,
          'shifted_transition')
    check(right['R'] - left['R'] == Fraction(2 ** total * delta,
                                            3 ** (i + 1) * d * dp),
          'completion_difference')
    check(cross == Fraction(2 ** total * 3 ** i * delta,
                            3 ** (left['tau'] + right['tau'])),
          'primitive_determinant')
    check((cross == 0) == (delta == 0) == (left['R'] == right['R']),
          'change_equivalence')
    if not delta:
        check(left['h'] == right['h'] and left['E'] == right['E'] and
              left['intrinsic'] == right['intrinsic'], 'zero_defect_invariants')
        return
    check(vp(cross, 2) == total + vp(delta, 2), 'determinant_two_valuation')
    check(vp(cross, 3) == i - left['tau'] - right['tau'] + vp(delta, 3),
          'determinant_three_valuation')
    check(i - left['tau'] - right['tau'] + vp(delta, 3) >= 0,
          'ternary_cancellation_constraint')
    common = gcd(left['h'], right['h'])
    check(delta % common == 0, 'common_cofactor_divides_defect')
    intrinsic_common = gcd(left['intrinsic'], right['intrinsic'])
    check((cross // 2 ** vp(cross, 2)) % intrinsic_common == 0,
          'common_intrinsic_cofactor_divides_odd_determinant')
    minimum_precision = min(left['E'], right['E'])
    if left['E'] != right['E']:
        check(vp(cross, 2) == minimum_precision, 'unequal_precision_minimum')
    else:
        check(vp(cross, 2) > minimum_precision, 'equal_precision_cancellation')
    av = 1 + vp(dp, 3) + left['v']
    bv = vp(delta, 3)
    out = vp(d, 3) + right['v']
    if av != bv:
        check(out == min(av, bv), 'nonresonant_ternary_transport')
    else:
        check(out >= av, 'resonant_ternary_transport')


def generic_controls():
    for source in range(1, 128, 2):
        state, total, offset = source, 0, 0
        for i in range(16):
            a, next_state = odd_step(state)
            next_offset = 3 * offset + 2 ** total
            next_total = total + a
            lefts = [phase(source, i, total, offset, state, c) for c in CENTERS]
            rights = [phase(source, i + 1, next_total, next_offset, next_state, c)
                      for c in CENTERS]
            for left in lefts:
                for right in rights:
                    transition(left, right, a)
            state, total, offset = next_state, next_total, next_offset


def reset_control(k, h):
    assert k >= 0 and h > 0 and h % 18 == 1
    E = 6 * k + 5
    source = (2 ** E * h - 11) // 3
    m = 2 * k + 1
    word = [1] + [1, 2] * m
    labels = [Fraction(1)] + [Fraction(5 if j % 2 == 0 else 7)
                              for j in range(2 * m + 1)]
    h0 = (2 ** (E - 3) * h - 1) // 3
    check(3 * source + 11 == 2 ** E * h and source > 0 and source % 2,
          'reset_source_integrality')
    check(source + 1 == 8 * h0 and gcd(h0, 6) == 1,
          'reset_incoming_cofactor')
    state, total, offset = source, 0, 0
    previous = None
    unique = set()
    changes = 0
    for i, center in enumerate(labels):
        current = phase(source, i, total, offset, state, center)
        unique.add(current['R'])
        check(state >= source, 'reset_original_target_odd_checkpoints')
        if i == 0:
            check(current['R'] == 1 and current['E'] == 3 and
                  current['v'] == 0 and current['h'] == h0,
                  'reset_initial_coordinates')
        else:
            check(current['R'] == Fraction(11, 3) and current['P'] == 11 and
                  current['D'] == 3 and current['E'] == E and current['h'] == h and
                  current['v'] == i - 1 and current['tau'] == i - 1,
                  'reset_all_later_coordinates')
            check(current['intrinsic'] == h, 'reset_intrinsic_cofactor')
        if previous is not None:
            transition(previous, current, word[i - 1])
            cross = current['P'] * previous['D'] - previous['P'] * current['D']
            check(cross == (8 if i == 1 else 0), 'reset_fixed_determinant')
            changes += current['R'] != previous['R']
        if i == len(word):
            break
        a, next_state = odd_step(state)
        check(a == word[i], 'reset_actual_valuations')
        # Check every shortcut state, retaining the original source as target.
        shortcut = (3 * state + 1) // 2
        check(shortcut >= source, 'reset_original_target_shortcut_states')
        for _ in range(a - 1):
            shortcut //= 2
            check(shortcut >= source, 'reset_original_target_shortcut_states')
        check(shortcut == next_state, 'reset_shortcut_vs_odd_endpoint')
        previous = current
        offset, total, state = 3 * offset + 2 ** total, total + a, next_state
    check(unique == {Fraction(1), Fraction(11, 3)} and changes == 1,
          'reset_two_approximants_one_change')
    check(total == 6 * k + 4 and len(word) == 4 * k + 3,
          'reset_prefix_horizon')
    check(state == 2 * 3 ** (4 * k + 2) * h - 5,
          'reset_final_endpoint')
    check(odd_step(state)[0] != 1, 'reset_shadow_cannot_continue_one_more_copy')
    return {'k': k, 'h': str(h), 'source': str(source), 'odd_steps': len(word),
            'division_total': total, 'initial_precision': 3,
            'post_reset_precision': E, 'incoming_cofactor': str(h0),
            'outgoing_cofactor': str(h), 'distinct_heights': [1, 11],
            'nonzero_primitive_determinant': 8,
            'all_shortcut_states_at_least_original_source': True}


def benchmark_controls(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    records = data['prefix_records']
    actual_count = formal_count = 0
    for record in records:
        if not record['actual_prefix']:
            formal_count += 1
            continue
        actual_count += 1
        source = int(record['source'])
        state, total, offset = source, 0, 0
        for prescribed in record['word']:
            a, next_state = odd_step(state)
            check(a == prescribed, 'benchmark_actual_word')
            state, total, offset = next_state, total + a, 3 * offset + 2 ** total
        check(total + 1 == record['shortcut_precision_bits'],
              'benchmark_complete_odd_precision')
        for recorded in record['phases']:
            c = recorded['center']
            center = Fraction(int(c['numerator']), int(c['denominator']))
            current = phase(source, len(record['word']), total, offset, state, center)
            comp = recorded['completion']
            check(-current['R'] == Fraction(int(comp['numerator']),
                                            int(comp['denominator'])),
                  'benchmark_source_completion_sign')
            check(current['E'] == recorded['source_precision'] and
                  current['tau'] == recorded['ternary_cancellation'] and
                  current['h'] == int(recorded['cofactor_away_from_2_3']),
                  'benchmark_reduced_phase_coordinates')
    return {'path': str(path), 'sha256': sha256(raw).hexdigest(),
            'actual_prefix_records_checked': actual_count,
            'formal_prefix_records_not_used_as_actual': formal_count,
            'carry_cell_exclusions_claimed': 0}


def main():
    parser = ArgumentParser()
    parser.add_argument('--benchmark', type=Path)
    args = parser.parse_args()
    generic_controls()
    ks = [0, 1, 2, 3, 5, 8, 13, 21, 34, 55]
    hs = [1, 19, 37, 55, 73, 19 ** 2, 19 ** 3, 19 ** 5, 19 ** 8]
    examples = [reset_control(k, h) for k in ks for h in hs]
    benchmark = benchmark_controls(args.benchmark) if args.benchmark else None
    receipt = {
        'status': 'passed', 'arithmetic': 'Exact Python integers and Fraction only.',
        'driver_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'counts': dict(sorted(COUNTS.items())), 'total_checks': sum(COUNTS.values()),
        'finite_scope': {
            'generic_sources': 'All positive odd sources below 128.',
            'odd_transitions_per_generic_source': 16,
            'centers': [str(c) for c in CENTERS],
            'adjacent_center_pairs': 'All 16 ordered pairs.',
            'reset_k_parameters': ks, 'reset_h_parameters': [str(h) for h in hs],
            'reset_families_checked': len(examples)},
        'shared_benchmark': benchmark,
        'infinite_claims_proved_in_note_not_by_sampling': [
            'Reduction, determinant, valuation, and cofactor formulas for arbitrary actual finite prefixes.',
            'Two-parameter reset family for every k>=0 and every positive h congruent to 1 modulo 18.',
            'No source-independent bound for post-reset cofactor from fixed reduced completion heights and determinants.'],
        'not_claimed': ['Uniform residual descent', 'Membership of reset sources in the residual family',
                        'An infinite nonterminating positive trajectory',
                        'An algebraicity premise or real-error estimate',
                        'Fixed-prime smoothness of the incoming reset cofactor'],
        'reset_examples': examples}
    out = HERE / 'approximation_changes_receipt.json'
    out.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': receipt['status'], 'total_checks': receipt['total_checks'],
                      'reset_families_checked': len(examples),
                      'shared_benchmark': benchmark, 'receipt': str(out)}, indent=2))


if __name__ == '__main__':
    main()
