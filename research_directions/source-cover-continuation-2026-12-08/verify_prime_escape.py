#!/usr/bin/env python3
"""Exact finite controls; does not verify the imported unit theorem."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
counts = Counter()


def check(test, category):
    assert test, category
    counts[category] += 1


def compositions(total):
    if total == 0:
        yield ()
    else:
        for first in range(1, total + 1):
            for tail in compositions(total - first):
                yield (first,) + tail


def word_data(word):
    b, w = 0, 0
    for a in word:
        b = 3*b + 2**w
        w += a
    return len(word), w, b


def actual_end(x, word):
    for a in word:
        t = 3*x + 1
        check(t % (2**a) == 0 and (t // (2**a)) % 2 == 1,
              'actual_word_oddness')
        x = t // (2**a)
    return x


def zero_run_bound(centers):
    lo, hi = min(centers), max(centers)
    eta = 3*hi / (3*hi-1)
    ratio = 17*hi/lo
    power, k = Q(1), 0
    while power < ratio:
        power *= eta
        k += 1
    return k, eta, ratio


def prime_exponents(n):
    n = abs(n)
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def exponent_vector(pair):
    out = {}
    for coordinate, value in enumerate(pair):
        for p, exponent in prime_exponents(value.numerator).items():
            out[coordinate, p] = exponent
        for p, exponent in prime_exponents(value.denominator).items():
            out[coordinate, p] = out.get((coordinate, p), 0) - exponent
    return out


def rank(vectors):
    keys = sorted({k for row in vectors for k in row})
    matrix = [[Q(row.get(k, 0)) for k in keys] for row in vectors]
    pivot = 0
    for col in range(len(keys)):
        found = next((r for r in range(pivot, len(matrix)) if matrix[r][col]), None)
        if found is None:
            continue
        matrix[pivot], matrix[found] = matrix[found], matrix[pivot]
        lead = matrix[pivot][col]
        matrix[pivot] = [x/lead for x in matrix[pivot]]
        for r in range(len(matrix)):
            if r != pivot and matrix[r][col]:
                factor = matrix[r][col]
                matrix[r] = [x-factor*y for x,y in zip(matrix[r], matrix[pivot])]
        pivot += 1
        if pivot == len(matrix):
            break
    return pivot


def main():
    centers = [Q(1), Q(5), Q(7), Q(9,5), Q(5,3), Q(11,3)]
    eta = 3*max(centers)/(3*max(centers)-1)
    words = 0
    zero_pairs = 0
    for total in range(1, 11):
        for word in compositions(total):
            words += 1
            ell, w, b = word_data(word)
            check(b >= 3**(ell-1), 'ordered_numerator_lower_bound')
            modulus = 2**(w+1)
            residue = ((2**w-b)*pow(3**ell, -1, modulus)) % modulus
            check(residue > 0 and residue % 2 == 1, 'complete_source_residue')
            for shift in (0, 2):
                y = residue + shift*modulus
                yp = actual_end(y, word)
                check(2**w*yp == 3**ell*y+b, 'actual_return_equation')
                for c, cp in product(centers, repeat=2):
                    u,v = c.numerator,c.denominator
                    up,vp = cp.numerator,cp.denominator
                    z,zp = v*y+u,vp*yp+up
                    defect = b+2**w*cp-3**ell*c
                    rhs = v*vp*defect
                    check(rhs.denominator == 1, 'integral_shifted_rhs')
                    check(2**w*v*zp-3**ell*vp*z == rhs,
                          'shifted_return_identity')
                    check(z > 0 and zp > 0 and z % 2 == zp % 2 == 0,
                          'positive_even_shifts')
                    if defect:
                        aa = Q(2**w*v, rhs)
                        bb = Q(-3**ell*vp, rhs)
                        check(aa*zp+bb*z == 1, 'fixed_coefficient_unit_reduction')
                    else:
                        zero_pairs += 1
                        growth = ((Q(yp)+cp)/cp)/((Q(y)+c)/c)
                        check(growth == Q(3**ell, 2**w)*c/cp,
                              'zero_defect_growth_identity')
                        check(growth >= eta, 'zero_defect_uniform_growth')

    dictionaries = [[Q(1)], [Q(5),Q(7)], [Q(1),Q(5),Q(7)],
                    [Q(5,3),Q(7,3)], centers]
    run_constants = []
    for dictionary in dictionaries:
        r, eta_c, ratio = zero_run_bound(dictionary)
        check(eta_c**(r-1) < ratio <= eta_c**r, 'minimal_zero_run_constant')
        for n in (1, 3, 127, 2**163-1):
            actual_ratio = (1+Q(17*n,min(dictionary)))/(1+Q(n,max(dictionary)))
            check(actual_ratio < ratio, 'near_target_normalized_range')
        run_constants.append({'centers':[str(c) for c in dictionary],
                              'R_C':r,'eta':str(eta_c),'range_ratio':str(ratio)})
    check(run_constants[0]['R_C'] == 7, 'center_one_seven_vertices')

    # Independent exhaustive path deletion: coverage masks and every subset
    # of edges whose two endpoints are covered. Bad edges stand for either
    # a long return or a nonzero smooth/smooth return.
    graph_cases = 0
    for length in range(0, 11):
        for cover_mask in range(2**length):
            covered = [bool(cover_mask & (1<<i)) for i in range(length)]
            cc = [i for i in range(length-1) if covered[i] and covered[i+1]]
            for edge_mask in range(2**len(cc)):
                bad = {edge for k,edge in enumerate(cc) if edge_mask & (1<<k)}
                components = []
                size = 0
                for i in range(length):
                    if not covered[i]:
                        if size:
                            components.append(size)
                        size = 0
                    elif size and i-1 not in bad:
                        size += 1
                    else:
                        if size:
                            components.append(size)
                        size = 1
                if size:
                    components.append(size)
                r = max([1]+components)
                uncovered = length-sum(covered)
                check(len(components) <= uncovered+1+len(bad),
                      'covered_component_count')
                check(length-uncovered <= r*(uncovered+1+len(bad)),
                      'covered_vertices_bound')
                check((r+1)*uncovered >= length-r*(1+len(bad)),
                      'escape_rearrangement')
                graph_cases += 1

    # The coefficient pair costs one rank, even when its components have
    # numerous prime factors outside the pool. Sign contributes torsion.
    rank_examples = []
    for pool in ([],[2],[2,3],[2,3,5]):
        base = [exponent_vector(pair) for p in pool
                for pair in [(Q(p),Q(1)),(Q(1),Q(p))]]
        check(rank(base) == 2*len(pool), 'product_unit_group_rank')
        for pair in [(Q(35,11),Q(-221,19)),(Q(2),Q(-3)),(Q(-1),Q(1))]:
            rr = rank(base+[exponent_vector(pair)])
            check(rr <= 2*len(pool)+1, 'one_coefficient_generator_rank')
            check(8*rr+8 <= 16*len(pool)+16, 'unit_bound_rank_exponent')
            rank_examples.append({'pool':pool,'coefficients':[str(x) for x in pair],
                                  'rank':rr})
    check(rank_examples[6]['rank'] == 5, 'many_coefficient_primes_one_extra_rank')

    a,b = Q(233093,9000000),Q(21603677,1000000)
    check(a-Q(3,256) == Q(510497,36000000) > 0,
          'positive_density_coefficient')
    check(a/Q(8) == Q(233093,72000000), 'center_one_limit_coefficient')
    check(3**255 < 2**405, 'short_word_total_certificate')
    for r in (1,7,21,65,98,137):
        D = 64*r-1
        w = (3**D).bit_length()-1+4
        check(2**(w-4) < 3**D < 2**(w-3), 'word_total_log_floor')
        for m in range(64, 1025):
            d = 3*m//4
            long_bound = (d-1)//(D+1)
            check(Q(r*long_bound) <= Q(3*m,256), 'long_edge_density_charge')
            for f in (0,1,17):
                exact = (a*m-b-r*(1+long_bound+f))/(r+1)
                simple = ((a-Q(3,256))*m-b-r*(1+f))/(r+1)
                check(exact >= simple, 'explicit_density_simplification')

    for exponent in range(1,1025):
        for m in (2**exponent,2**exponent+1,2**(exponent+1)-1):
            pool_bound = (m.bit_length()-1)//32
            check(2**(32*pool_bound) <= m, 'growing_prime_pool_square_root')

    cycle = {'source':1,'word':[2],'return_occurrences':9,
             'distinct_starting_states':1,'distinct_nonzero_endpoint_pairs':1,
             'purpose':'Repeated cycles cannot be counted as distinct unit solutions; the order-rigidity hypothesis is essential.'}
    check(actual_end(1,(2,)) == 1 and 1+4-3 > 0,
          'repeated_state_distinctness_countercontrol')
    bindings = [
        'research_directions/source-cover-continuation-2026-12-08/NEAR_TARGET_PRIME_ESCAPE.md',
        'research_directions/source-cover-continuation-2026-12-08/SOURCES.md',
        'research_directions/source-cover-continuation-2026-12-08/verify_prime_escape.py',
        'research_directions/source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md',
        'research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md',
    ]
    receipt = {
        'status':'passed','date':'2026-12-08','assertions':sum(counts.values()),
        'counts':dict(counts),'positive_words':words,'zero_defect_pairs':zero_pairs,
        'path_deletion_cases':graph_cases,'zero_run_constants':run_constants,
        'rank_controls':rank_examples,'distinctness_countercontrol':cycle,
        'source_sha256':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in bindings},
        'external_inputs':{
            'new':'Beukers--Schlickewei Theorem 1.1; imported bound 2^(8R+8), with coefficient-pair rank cost retained.',
            'inherited':'Rhin separation, used through the order-rigidity theorem.',
            'verified_by_finite_checks':False},
        'limitations':[
            'Finite identities, counting controls and rational constants only; not a proof of the imported deep inputs.',
            'No nonbase residual trajectory or full central-band survivor was constructed or replayed.',
            'No contrary source-specific upper bound on prime support or occupation was proved.'],
    }
    path = HERE/'prime_escape_receipt.json'
    path.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'status':'passed','assertions':receipt['assertions'],
                      'words':words,'path_cases':graph_cases,'receipt':str(path.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
