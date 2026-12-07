#!/usr/bin/env python3
"""Exact finite controls for the S-unit reduction, not a proof of finiteness."""
import argparse
import hashlib
import json
from pathlib import Path


def valuation(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def cofactor(n):
    for p in (2, 3):
        while n % p == 0:
            n //= p
    return n


def smooth(n, primes):
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    counts = dict(actual_transitions=0, nondegenerate_exits=0,
                  degenerate_one_steps=0, plateau_invariants=0,
                  wave_unit_identities=0, shifted_numerator_identities=0)
    triples = set()
    selected = {str(s): [] for s in ((2, 3), (2, 3, 5), (2, 3, 5, 7))}
    for y in range(1, 8192, 2):
        a = valuation(3*y+1, 2)
        yp = (3*y+1) >> a
        A, B, C = (1 << (a-1))*(yp+1), 3*(y+1)//2, 1 << (a-1)
        assert B+C-A == 1
        assert (2*B//3-1, A//C-1, 1+valuation(C, 2)) == (y, yp, a)
        counts['actual_transitions'] += 1
        if a >= 2:
            terms = (B, C, -A)
            for mask in range(1, 8):
                assert sum(terms[i] for i in range(3) if mask & (1 << i)) != 0
            assert (B, C, A) not in triples
            triples.add((B, C, A))
            counts['nondegenerate_exits'] += 1
            for s in ((2, 3), (2, 3, 5), (2, 3, 5, 7)):
                if smooth(y+1, s) and smooth(yp+1, s):
                    assert all(smooth(z, s) for z in (A, B, C))
                    selected[str(s)].append([y, a, yp])
        else:
            assert A == B and C == 1
            assert cofactor(y+1) == cofactor(yp+1)
            counts['degenerate_one_steps'] += 1
            X, Y = 3*(y+1)//2, (3*y+1)//2
            assert X-Y == 1
            counts['wave_unit_identities'] += 1
    for start in range(1, 256, 2):
        y, S, B, n, seen = start, 0, 0, 0, set()
        while y not in seen and n < 80:
            seen.add(y)
            k, u, w = valuation(y+1, 2), valuation(y+1, 3), cofactor(y+1)
            assert y+1 == 2**k*3**u*w
            assert B + 2**S + start*3**n == 2**S*(y+1)
            if u < n:
                q = 3**(n-u)
                p = (B+2**S)//3**u
                assert (B+2**S) % 3**u == 0
                assert p+start*q == 2**(S+k)*w
                counts['shifted_numerator_identities'] += 1
            a = valuation(3*y+1, 2)
            yp = (3*y+1) >> a
            if a == 1:
                assert valuation(yp+1, 2) == k-1
                assert valuation(yp+1, 3) == u+1
                assert cofactor(yp+1) == w
                counts['plateau_invariants'] += 1
            B = 3*B + 2**S
            S += a
            n += 1
            y = yp
    result = {
        'status': 'passed',
        'scope': 'Finite exact mapping, nondegeneracy, inverse mapping, plateau and numerator controls. The external S-unit finiteness theorem is not computationally verified.',
        'bounds': {'odd_sources_below': 8192, 'orbit_starts_below': 256,
                   'orbit_horizon': 80, 'stop_at_first_repetition': True},
        'counts': counts,
        'sample_smooth_exits_below_bound': selected,
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'counts': counts}, indent=2))


if __name__ == '__main__':
    main()
