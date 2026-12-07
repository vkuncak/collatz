#!/usr/bin/env python3
"""Exact finite controls for the finite-center unit-equation reduction.

The cited unit theorem and infinite conclusions are not tested numerically.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path


COUNTS: Counter[str] = Counter()


def check(condition: bool, kind: str) -> None:
    assert condition, kind
    COUNTS[kind] += 1


def v2(n: int) -> int:
    assert n != 0
    n = abs(n)
    return (n & -n).bit_length() - 1


def qv2(x: Fraction) -> int:
    assert x
    return v2(x.numerator) - v2(x.denominator)


def step(y: int) -> tuple[int, int]:
    assert y > 0 and y % 2 == 1
    a = v2(3 * y + 1)
    return a, (3 * y + 1) >> a


def shifted(c: Fraction, y: int) -> int:
    return c.denominator * y + c.numerator


def smooth(n: int, primes: tuple[int, ...]) -> bool:
    assert n > 0
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def distinct_path(start: int, cap: int = 500) -> tuple[list[int], list[int]]:
    ys = [start]
    aa: list[int] = []
    seen = {start}
    while len(aa) < cap:
        a, nxt = step(ys[-1])
        if nxt in seen:
            break
        aa.append(a)
        ys.append(nxt)
        seen.add(nxt)
    return ys, aa


def verify_labeled_path(ys: list[int], aa: list[int], cs: list[Fraction],
                        dictionary: tuple[Fraction, ...], kind: str) -> dict:
    assert len(ys) == len(cs) == len(aa) + 1
    assert set(cs) <= set(dictionary)
    q = 0
    zero_run_start = 0
    zero_run_valuation = 0
    qsum = Fraction(0)
    t = Fraction(1)
    for i, a in enumerate(aa):
        y, yp, c, cp = ys[i], ys[i + 1], cs[i], cs[i + 1]
        check(step(y) == (a, yp), kind + '_actual')
        delta = 1 - 3 * c + (1 << a) * cp
        qnext = qsum + t / 3
        tnext = t * Fraction(1 << a, 3)
        check(qnext + cp * tnext - qsum - c * t == t * delta / 3,
              kind + '_completion_transport')
        if delta == 0:
            zero_run_valuation += a
            e0 = v2(shifted(cs[zero_run_start], ys[zero_run_start]))
            ei = v2(shifted(cp, yp))
            check(ei == e0 - zero_run_valuation >= 1,
                  kind + '_zero_run_budget')
        else:
            q += 1
            zero_run_start = i + 1
            zero_run_valuation = 0
        qsum, t = qnext, tnext
    umax = max(c.numerator for c in dictionary)
    h = (umax * (ys[0] + 1)).bit_length() - 1
    check(len(ys) <= h * ((1 << (q + 1)) - 1), kind + '_height_bound')
    for i, (y, c) in enumerate(zip(ys, cs)):
        check(v2(shifted(c, y)) <= h + i, kind + '_entry_height')
    return {'states': len(ys), 'nonzero_phase_edges': q, 'H_int': h}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', required=True, type=Path)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('finite_centers_receipt.json'))
    args = parser.parse_args()
    centers = tuple(map(Fraction, [1, 3, 5, 7, 17, 25, 37, 55, 41, 61, 91])) + (
        Fraction(5, 3), Fraction(7, 5), Fraction(11, 5))
    for c in centers:
        check(c >= 1 and c.numerator % 2 == c.denominator % 2 == 1,
              'center_hypotheses')

    zero_count = 0
    nonzero_count = 0
    denominator_only_coefficient_examples = []
    for y in range(1, 1024, 2):
        a, yp = step(y)
        pa = 1 << a
        for c in centers:
            u, d = c.numerator, c.denominator
            z = shifted(c, y)
            for cp in centers:
                up, dp = cp.numerator, cp.denominator
                zp = shifted(cp, yp)
                terms = (3 * dp * z, d * up * pa, -d * pa * zp)
                rhs = dp * (3 * u - d)
                delta = 1 - 3 * c + pa * cp
                check(sum(terms) == rhs > 0, 'integer_phase_equation')
                check(terms[0] + terms[1] > 0 and
                      terms[1] + terms[2] == -d * dp * pa * yp < 0,
                      'forced_nonzero_pair_subsums')
                check((terms[0] + terms[2] == 0) == (delta == 0),
                      'complete_degeneracy_classification')
                check(all(term != 0 for term in terms), 'singleton_subsums')
                if delta == 0:
                    zero_count += 1
                    check(Fraction(yp) + cp == Fraction(3, pa) * (y + c),
                          'zero_edge_affine_transport')
                    check(v2(zp) == v2(z) - a >= 1, 'zero_edge_dyadic_transport')
                    check(a == qv2(3 * c - 1), 'zero_edge_unique_valuation')
                else:
                    nonzero_count += 1
                if d > 1 and smooth(z, (2,)) and smooth(zp, (2,)):
                    if len(denominator_only_coefficient_examples) < 10:
                        denominator_only_coefficient_examples.append({
                            'y': y, 'a': a, 'next': yp, 'c': str(c), 'next_c': str(cp),
                            'shift': z, 'next_shift': zp, 'S': [2],
                            'center_denominator': d, 'delta': str(delta)})

    graph = {}
    for c in centers:
        a = qv2(3 * c - 1)
        nxt = (3 * c - 1) / (1 << a)
        inside = [(b, cp) for cp in centers for b in range(1, 15)
                  if (1 << b) * cp == 3 * c - 1]
        check(len(inside) <= 1, 'functional_anchor_graph')
        check(inside == ([(a, nxt)] if nxt in centers else []),
              'anchor_graph_edge_formula')
        if inside:
            graph[str(c)] = {'a': a, 'next': str(nxt)}
    check(graph['5'] == {'a': 1, 'next': '7'} and
          graph['7'] == {'a': 2, 'next': '5'}, 'five_seven_cycle')
    check(graph['5/3'] == {'a': 2, 'next': '1'} and
          graph['11/5'] == {'a': 2, 'next': '7/5'}, 'rational_transients')

    path_summaries = []
    for start in range(1, 256, 2):
        ys, aa = distinct_path(start)
        policies = [
            [Fraction(1)] * len(ys),
            [centers[i % len(centers)] for i in range(len(ys))],
            [next((c for c in centers if smooth(shifted(c, y), (2, 3, 5, 7))),
                  centers[0]) for y in ys],
        ]
        for policy_i, cs in enumerate(policies):
            result = verify_labeled_path(ys, aa, cs, centers, 'finite_path')
            uncovered = sum(not any(smooth(shifted(c, y), (2, 3, 5, 7))
                                    for c in centers) for y in ys)
            if policy_i == 2:
                incident = sum(not smooth(shifted(cs[i], ys[i]), (2, 3, 5, 7)) or
                               not smooth(shifted(cs[i+1], ys[i+1]), (2, 3, 5, 7))
                               for i in range(len(aa)))
                check(incident <= 2 * uncovered, 'uncovered_incident_edge_count')
                nonzero_smooth = sum(
                    1 - 3 * cs[i] + (1 << a) * cs[i+1] != 0 and
                    smooth(shifted(cs[i], ys[i]), (2, 3, 5, 7)) and
                    smooth(shifted(cs[i+1], ys[i+1]), (2, 3, 5, 7))
                    for i, a in enumerate(aa))
                check(result['nonzero_phase_edges'] <= nonzero_smooth + 2 * uncovered,
                      'finite_escape_count_decomposition')
            if start in (1, 3, 27, 127, 255):
                path_summaries.append({'source': start, 'policy': policy_i,
                                       **result, 'uncovered_states': uncovered})

    shadow_examples = []
    for k in range(1, 61):
        source = (1 << (3*k + 1)) - 5
        ys = [source]
        aa = [1, 2] * k
        for a in aa:
            actual_a, nxt = step(ys[-1])
            check(a == actual_a, 'shadow_actual_prefix')
            ys.append(nxt)
        cs = [Fraction(5 if i % 2 == 0 else 7) for i in range(len(ys))]
        check(len(set(ys)) == len(ys), 'shadow_distinct_states')
        check(all(y >= source for y in ys), 'shadow_survival')
        check(all(smooth(shifted(c, y), (2, 3)) for c, y in zip(cs, ys)),
              'shadow_phase_smoothness')
        result = verify_labeled_path(ys, aa, cs, (Fraction(5), Fraction(7)), 'shadow')
        check(result['nonzero_phase_edges'] == 0 and
              v2(shifted(cs[0], source)) == 3*k+1 and
              v2(shifted(cs[-1], ys[-1])) == 1, 'shadow_exact_budget')
        check(step(ys[-1])[0] == 3, 'shadow_exit')
        if k in (1, 9, 60):
            shadow_examples.append({'k': k, 'source': str(source), **result,
                                    'entry_precision': 3*k+1, 'used_precision': 3*k})

    # A repeated positive orbit can revisit the finite exceptional set forever.
    ys = [1] * 101
    aa = [2] * 100
    cs = [Fraction(5, 3) if i % 2 == 0 else Fraction(1) for i in range(101)]
    cycle_result = verify_labeled_path(ys, aa, cs,
                                      (Fraction(1), Fraction(5, 3)), 'cycle_control')
    check(all(smooth(shifted(c, y), (2,)) for c, y in zip(cs, ys)),
          'cycle_control_all_smooth')
    labeled = {(ys[i], aa[i], ys[i+1], cs[i], cs[i+1]) for i in range(100)}
    check(len(labeled) == 2 and cycle_result['nonzero_phase_edges'] == 50,
          'cycle_control_distinctness_required')

    receipt_path = args.repo / 'research_directions/trajectory-bridges/comparative_trace_receipt.json'
    receipt_bytes = receipt_path.read_bytes()
    trace = json.loads(receipt_bytes)
    formal_aa = [a for a, count in trace['formal']['valuation_word_rle']
                 for _ in range(count)]
    y = Fraction(int(trace['source']['normalized_source_z']))
    failure = None
    first_fraction = None
    for i, a in enumerate(formal_aa, 1):
        y = (3*y + 1) / (1 << a)
        if failure is None and (y.denominator != 1 or y.numerator % 2 != 1):
            failure = i
        if first_fraction is None and y.denominator != 1:
            first_fraction = i
    check(failure == 17 and first_fraction == 18, 'J71_actualness_boundary')
    check(y.denominator == 1 << 587, 'J71_final_denominator')
    check(trace['formal']['source_bits_matched_exactly'] == 52,
          'J71_frozen_source_precision')

    output = {
        'status': 'passed',
        'scope': 'Exact finite controls for phase-center algebra, degeneracy classification, source-height budgets, and examples. No numerical verification of ESS or infinite Collatz conclusions.',
        'driver_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'arithmetic': 'Python integers and fractions.Fraction only; no floating-point inequality certification.',
        'center_dictionary': [str(c) for c in centers],
        'one_step_sources': {'odd_start_min': 1, 'odd_start_max': 1023, 'sources': 512,
                             'ordered_center_pairs': len(centers)**2,
                             'zero_phase_transitions': zero_count,
                             'nonzero_phase_transitions': nonzero_count},
        'denominator_coefficient_examples': denominator_only_coefficient_examples,
        'anchor_graph': graph,
        'finite_paths': {'odd_sources': 128, 'policies_per_path': 3,
                         'selected_examples': path_summaries},
        'shadow_family': {'k_min': 1, 'k_max': 60, 'examples': shadow_examples,
                          'whole_family_termination_claimed': False},
        'repeated_cycle_control': {'source': 1, 'states': 101, 'S': [2],
                                  'centers': ['5/3', '1'],
                                  'distinct_labeled_transitions': 2,
                                  **cycle_result},
        'J71_control': {'input_sha256': hashlib.sha256(receipt_bytes).hexdigest(),
                       'first_not_odd_integer_checkpoint': failure,
                       'first_noninteger_checkpoint': first_fraction,
                       'final_denominator_exponent': 587,
                       'source_precision': 52,
                       'unit_theorem_applied_to_formal_word': False},
        'external_input': {'title': 'Evertse--Schlickewei--Schmidt Theorem 1.1',
                           'url': 'https://arxiv.org/pdf/math/0409604',
                           'dimension': 3, 'rank': '2|S|+1',
                           'bound_per_center_pair': 'exp(18^9(2|S|+2))',
                           'theorem_numerically_verified': False},
        'counts': dict(sorted(COUNTS.items())),
        'total_checks': sum(COUNTS.values()),
        'limits': {'fixed_dictionary_assumed': True, 'fixed_prime_set_assumed': True,
                   'nonrepetition_required_for_global_distinct_solution_count': True,
                   'effective_last_exceptional_index_proved': False,
                   'positive_escape_density_proved': False,
                   'uniform_residual_descent_proved': False,
                   'Collatz_proved': False},
    }
    args.output.write_text(json.dumps(output, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'total_checks': output['total_checks'],
                      'output': str(args.output)}, indent=2))


if __name__ == '__main__':
    main()
