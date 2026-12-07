#!/usr/bin/env python3
"""Exact finite audit of the source equidistribution identities.

This checks source admissibility, the terminal-oddness CRT phase,
the wrapped partial-source congruence (including even censoring),
source injectivity, and the exact hypergeometric composition fibers.
It does not numerically establish the asymptotic Fourier/discrepancy
bounds; those depend on the analytic proofs in the companion notes.
"""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json


def compositions(total, length):
    for cuts in combinations(range(1, total), length - 1):
        marks = (0,) + cuts + (total,)
        yield tuple(marks[j + 1] - marks[j] for j in range(length))


def word_data(word):
    sums, offsets = [0], [0]
    for letter in word:
        offsets.append(3 * offsets[-1] + (1 << sums[-1]))
        sums.append(sums[-1] + letter)
    return sums, offsets


def source(word):
    sums, offsets = word_data(word)
    m, u, numerator = len(word), sums[-1], offsets[-1]
    modulus = 1 << (u + 1)
    representative = ((1 << u) - numerator) * pow(3**m, -1, modulus)
    return representative % modulus


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def run(max_total=13, max_length=6):
    checks = Counter()
    examples = []
    for s in range(1, max_total + 1):
        for n in range(1, min(s, max_length) + 1):
            source_set = set()
            fibers = {}
            for a in compositions(s, n):
                sums, offsets = word_data(a)
                B, M, P = offsets[-1], 3**n, 1 << (s + 1)
                Ra = source(a)
                assert 0 < Ra < P and Ra % 2 == 1
                assert Ra not in source_set
                source_set.add(Ra)
                z = Ra
                for letter in a:
                    numerator = 3 * z + 1
                    assert numerator % (1 << letter) == 0
                    z = numerator // (1 << letter)
                    assert z > 0 and z % 2 == 1
                Y = (M * Ra + B) // (1 << s)
                assert M * Ra + B == (1 << s) * Y
                assert Y == z and Y % 2 == 1
                Fmod = B * pow(1 << s, -1, M) % M
                # Equivalent to the phase identity at t=1; multiplying
                # this integer congruence proves it for every integer t.
                assert (Y - (M + 1) * Fmod - M) % (2 * M) == 0
                checks['exact_sources_and_CRT_phases'] += 1

                for h in range(1, s + 1):
                    p = max(j for j, Sj in enumerate(sums) if Sj < h)
                    Tp, c = sums[p], h - sums[p]
                    m, u = n - p, s - h + 1
                    b = (a[p] - c + 1,) + a[p + 1:]
                    assert len(b) == m and sum(b) == u and min(b) >= 1
                    bsums, boffsets = word_data(b)
                    Bb, Rb = boffsets[-1], source(b)
                    C = 3**(m - 1) * (3 * offsets[p] + (1 << Tp) - (1 << (h - 1)))
                    assert B == (1 << (h - 1)) * Bb + C
                    lam = C * pow(3**m, -1, P) % P
                    assert (3**p * Ra + lam - (1 << (h - 1)) * Rb) % P == 0
                    checks['wrapped_source_congruences'] += 1
                    if c % 2 == 0:
                        assert C % (3**m) != 0
                        checks['even_censor_modular_translations'] += 1
                        if len(examples) < 3:
                            examples.append({'word': a, 'h': h, 'p': p,
                                             'c': c, 'C': C, 'lambda': lam,
                                             'modulus': P})

                    key = (h, Ra % (1 << h))
                    J, remaining_ones = s - h, n - p - 1
                    if key not in fibers:
                        fibers[key] = {
                            'metadata': (p, m, u, J, remaining_ones),
                            'count': 0,
                            'histograms': [Counter() for _ in range(J + 1)]
                        }
                    fiber = fibers[key]
                    assert fiber['metadata'] == (p, m, u, J, remaining_ones)
                    fiber['count'] += 1
                    for ell in range(J + 1):
                        ones = sum(h <= Sj < h + ell for Sj in sums[1:-1])
                        fiber['histograms'][ell][ones] += 1

            assert len(source_set) == comb(s - 1, n - 1)
            checks['injective_source_maps'] += 1
            for (h, residue), fiber in fibers.items():
                p, m, u, J, R = fiber['metadata']
                assert fiber['count'] == comb(J, R) == comb(s - h, m - 1)
                for ell, hist in enumerate(fiber['histograms']):
                    lo, hi = max(0, R - (J - ell)), min(R, ell)
                    assert min(hist) == lo and max(hist) == hi
                    assert set(hist) == set(range(lo, hi + 1))
                    for value in range(ell + 1):
                        assert hist[value] == choose(ell, value) * choose(J - ell, R - value)
                        checks['hypergeometric_count_identities'] += 1
                    checks['feasible_odd_count_ranges'] += 1
                checks['partial_source_fibers'] += 1

    return {
        'status': 'passed',
        'scope': {'max_total': max_total, 'max_length': max_length},
        'checks': dict(sorted(checks.items())),
        'even_censor_examples': examples,
        'limitations': [
            'Finite exact arithmetic audit only.',
            'No numerical claim about the asymptotic Fourier or discrepancy decay.',
            'No conclusion about descent of a prescribed Collatz source.'
        ]
    }


if __name__ == '__main__':
    receipt = run()
    out = Path(__file__).with_name('source_equidistribution_receipt.json')
    out.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))
