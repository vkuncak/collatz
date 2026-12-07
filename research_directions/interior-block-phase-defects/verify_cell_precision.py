#!/usr/bin/env python3
"""Exact finite source-precision cost for six predeclared interior cells."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import json

C = Counter()


def check(test, label):
    if not test:
        raise AssertionError(label)
    C[label] += 1


def exact(x):
    x = F(x)
    return {'numerator': str(x.numerator), 'denominator': str(x.denominator)}


def power2(x):
    return (x & -x).bit_length() - 1


def numerator(pos):
    result = 0
    for S in pos[:-1]:
        result = 3 * result + (1 << S)
    return result


def independent_numerator(pos):
    return sum(3 ** (len(pos) - 2 - i) * (1 << S) for i, S in enumerate(pos[:-1]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    shared_path = args.repo / 'research_directions/approximation-benchmark/benchmark_records.json'
    shared = json.loads(shared_path.read_text())
    output = []
    expected = {4: [(216, 216), (216, 207), (191, 162)],
                5: [(661, 661), (571, 546), (419, 390)]}
    for group in shared['carry_cells']:
        r = group['r']
        L = 2 * 3 ** r + 1
        N = (1 << L) - 1
        H = (3 ** (L + 2) + (13 if r % 2 == 0 else 29)) // 64
        b = power2(H)
        z, T0, n = H >> b, L + 6 + b, 17 * L // 8
        U = [(3 ** (L + 2 + i)).bit_length() - 1 - T0 for i in range(n + 1)]
        s = U[n]
        check(str(z) == group['normalized_source'] and str(N) == group['original_target']
              and n == group['n'] and s == group['critical_total'], 'same_declared_source_and_horizon')
        for cell_index, cell in enumerate(group['cells']):
            Y = int(cell['Y'])
            required = (Y << s) - 3 ** n * z
            for suffix_index, suffix in enumerate(([], cell['suffix'])):
                end, terminal = n - len(suffix), s - sum(suffix)
                x, actual, S = z, [], [0]
                previous = None
                result = None
                for p in range(end):
                    if p:
                        a = power2(3 * x + 1)
                        x = (3 * x + 1) >> a
                        actual.append(a)
                        S.append(S[-1] + a)
                        check(x > 0 and x % 2, 'actual_odd_prefix')
                    if p < 16:
                        continue
                    prefixB = numerator(S)
                    check((3 ** p * z + prefixB) == (x << S[-1]), 'actual_prefix_affine')
                    full_modulus = 1 << (S[-1] + 1)
                    check((3 ** p * z + prefixB - (1 << S[-1])) % full_modulus == 0,
                          'complete_prefix_source_bits')
                    cap_bad = S[-1] > U[p]
                    total_bad = S[-1] + end - p > terminal
                    if cap_bad or total_bad:
                        check(previous is not None, 'preceding_interval_retained')
                        result = {'reason': 'infeasible_actual_prefix', 'prefix': p,
                                  'source_bits': S[-1] + 1, 'coefficient_barrier_failed': cap_bad,
                                  'remaining_total_failed': total_bad,
                                  'actual_endpoint': str(x), 'actual_endpoint_below_original_target': x < N,
                                  'previous_interval_minus_Y': previous}
                        break
                    check(x >= N, 'surviving_original_target')
                    low = S + [S[-1] + i - p for i in range(p + 1, end)] + [terminal]
                    high = S + [min(U[i], terminal - end + i) for i in range(p + 1, end)] + [terminal]
                    for a in suffix:
                        low.append(low[-1] + a)
                        high.append(high[-1] + a)
                    for pos in (low, high):
                        check(len(pos) == n + 1 and pos[-1] == s and
                              all(pos[i] < pos[i + 1] for i in range(n)) and
                              all(pos[i] <= U[i] for i in range(n + 1)),
                              'extremal_word_all_guards')
                    lo, hi = F(numerator(low) - required, 1 << s), F(numerator(high) - required, 1 << s)
                    check(lo <= hi, 'ordered_sharp_interval')
                    if lo > 0 or hi < 0:
                        check(previous is not None, 'preceding_interval_retained')
                        check(numerator(low) == independent_numerator(low) and
                              numerator(high) == independent_numerator(high),
                              'certificate_independent_weighted_offsets')
                        result = {'reason': 'upper_loss' if hi < 0 else 'lower_loss',
                                  'prefix': p, 'source_bits': S[-1] + 1,
                                  'actual_endpoint': str(x),
                                  'interval_minus_Y': [exact(lo), exact(hi)],
                                  'previous_interval_minus_Y': previous,
                                  'required_numerator': str(required),
                                  'lower_numerator': str(numerator(low)),
                                  'upper_numerator': str(numerator(high))}
                        break
                    check(lo <= 0 <= hi, 'all_preceding_intervals_contain_cell')
                    previous = [exact(lo), exact(hi)]
                check(result is not None, 'finite_certificate_found')
                check(result['prefix'] == expected[r][cell_index][suffix_index], 'reported_first_cut')
                result.update(r=r, original_target=str(N), normalized_source=str(z),
                              Y=str(Y), n=n, s=s, fixed_suffix=list(suffix),
                              actual_prefix=actual, first_tested_prefix=16)
                output.append(result)
    report = {'status': 'passed', 'driver_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
              'shared_benchmark_sha256': sha256(shared_path.read_bytes()).hexdigest(),
              'arithmetic': 'Exact integers and fractions; no floating-point decisions.',
              'counts': dict(sorted(C.items())), 'total_checks': sum(C.values()),
              'certificates': output,
              'scope': 'First exclusion by the specified sharp prefix interval or its feasibility guards, for six predeclared cells and two suffix settings. No claim of first exclusion by every possible method or of uniform source-precision cost.'}
    (args.output_dir / 'cell_precision_receipt.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'total_checks': sum(C.values()),
                      'certificates': len(output)}, indent=2))


if __name__ == '__main__':
    main()
