#!/usr/bin/env python3
"""Independent review of the finite shared benchmark JSON.

No benchmark implementation is imported or executed. Rational reconstruction
uses ordinary continued fractions of residue/modulus, and cumulative extrema
are constructed backwards, independently of the benchmark's implementations.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json

COUNTS = Counter()


def check(label, value):
    if not value:
        raise AssertionError(label)
    COUNTS[label] += 1


def q(value):
    return F(int(value['numerator']), int(value['denominator']))


def pack(value):
    value = F(value)
    return {'numerator': str(value.numerator), 'denominator': str(value.denominator)}


def v(value, p=2):
    value = F(value)
    if not value:
        return None
    result = 0
    a, b = abs(value.numerator), value.denominator
    while a % p == 0:
        a //= p
        result += 1
    while b % p == 0:
        b //= p
        result -= 1
    return result


def H(value):
    return max(abs(value.numerator), value.denominator)


def sums(word):
    pos = [0]
    for a in word:
        pos.append(pos[-1] + a)
    return pos


def B(word):
    pos = sums(word)
    return sum(3**(len(word)-1-i) * 2**pos[i] for i in range(len(word)))


def cf_window(residue, modulus, bound):
    """All admissible candidates in 2*bound^2 < modulus, via Legendre.

    A primitive solution p = residue*q - modulus*h with |p|,q <= bound
    and odd q has gcd(h,q)=1 and |residue/modulus-h/q| < 1/(2q^2),
    so h/q occurs among the simple continued-fraction convergents.
    """
    n, d = residue, modulus
    h0, h1, q0, q1 = 0, 1, 1, 0
    result = set()
    while d:
        a, remainder = divmod(n, d)
        h2, q2 = a*h1+h0, a*q1+q0
        p = residue*q2 - modulus*h2
        if 0 < q2 <= bound and q2 % 2 and abs(p) <= bound and gcd(p, q2) == 1:
            result.add(F(p, q2))
        h0, h1, q0, q1 = h1, h2, q1, q2
        n, d = d, remainder
    return result


def review_reconstruction(item, expected, k):
    M, bound = 2**k, isqrt((2**k-1)//2)
    residue = expected % M
    check('reconstruction_input', item['precision_bits'] == k and int(item['residue']) == residue)
    check('reconstruction_budget', int(item['strict_symmetric_budget']) == bound and 2*bound**2 < M)
    candidates = cf_window(residue, M, bound)
    check('strict_window_at_most_one', len(candidates) <= 1)
    if k <= 16:
        # Centered residue enumeration over denominators, rather than pairs.
        brute = set()
        for denominator in range(1, bound+1, 2):
            numerator = residue*denominator % M
            if numerator > M//2:
                numerator -= M
            if abs(numerator) <= bound and gcd(numerator, denominator) == 1:
                brute.add(F(numerator, denominator))
        check('cf_vs_denominator_enumeration', candidates == brute)
    unique = next(iter(candidates), None)
    check('minimum_vs_bounds_scope', item['height_minimum_certified'] == (unique is not None))
    upper = q(item['upper_witness'])
    check('upper_is_admissible', upper.denominator % 2 == 1 and
          (upper.numerator - residue*upper.denominator) % M == 0)
    check('upper_height', int(item['height_upper_bound']) == H(upper))
    if unique is None:
        check('only_bounds_when_window_empty', item['unique_window_candidate'] is None and
              int(item['height_lower_bound']) == bound+1 <= H(upper))
    else:
        check('certified_global_minimum', q(item['unique_window_candidate']) == unique == upper and
              int(item['height_lower_bound']) == int(item['height_upper_bound']) == H(unique))
    check('small_denominator_flag', item['denominator_three_witness'] == (upper.denominator in (1, 3)))
    check('finite_only_reconstruction', item['infinite_address_identified'] is False)
    return unique is not None


def review_prefix(row):
    z, N, word = int(row['source']), int(row['original_target']), row['word']
    n, pos, numerator = len(word), sums(word), B(word)
    S, x = pos[-1], F(z)
    first_bad, targets = None, z >= N
    for j, a in enumerate(word, 1):
        check('positive_valuation_symbol', isinstance(a, int) and a >= 1)
        x = (3*x+1)/2**a
        if first_bad is None and (x.denominator != 1 or x.numerator % 2 != 1):
            first_bad = j
        targets = targets and x >= N
    actual, k = first_bad is None, S+1
    check('prefix_shape', row['odd_steps'] == n and row['division_total'] == S and
          row['shortcut_precision_bits'] == k and int(row['ordered_numerator']) == numerator)
    check('prefix_endpoint', q(row['endpoint']) == x == F(3**n*z+numerator,2**S))
    check('prefix_actual_label', row['actual_prefix'] == actual and row['first_invalid_odd_checkpoint'] == first_bad)
    check('target_is_original', row['all_odd_checkpoints_at_least_original_target'] == targets)
    residue = (2**S-numerator)*pow(3**n,-1,2**k) % 2**k
    check('full_odd_source_congruence', int(row['source_residue_mod_full_precision']) == residue and
          (z % 2**k == residue) == actual)
    code = sum(2**s for s in pos)
    check('terminal_odd_code_bit', int(row['formal_word_code']) == code and code // 2**S == 1)
    # The least positive nonmultiple of 3 in the index class.
    index = (-3*code) % 2**k
    index = next(index+j*2**k for j in range(1 if index == 0 else 0, 4)
                 if index+j*2**k > 0 and (index+j*2**k) % 3)
    eta = (index+3*code)//2**k
    anchor = F(2*eta-1,3)
    g = F(2**S*anchor-numerator,3**n)
    tree = row['tree']
    check('tree_index_anchor', int(tree['least_index']) == index and tree['shortcut_anchor'] == eta and
          q(tree['odd_anchor']) == anchor and eta in (2,4))
    check('tree_completion', q(tree['completion']) == g and int(tree['height']) == H(g) and
          tree['source_precision'] == v(g-z) and tree['equals_source'] == (g == z))
    check('tree_transport', g-z == F(2**S,3**n)*(anchor-x))
    check('tree_actual_precision', g == z or (v(g-z) >= k) == actual)
    certified = [0, 0]
    if actual:
        certified[0] = int(review_reconstruction(row['source_reconstruction'], z, k))
        certified[1] = int(review_reconstruction(row['address_reconstruction'], code, k))
    else:
        check('no_formal_reconstruction', row['source_reconstruction'] is None and row['address_reconstruction'] is None)
    for phase in row['phases']:
        c = q(phase['center'])
        g = -F(numerator+c*2**S,3**n)
        error = z-g
        check('phase_completion', q(phase['completion']) == g and int(phase['height']) == H(g))
        check('phase_transport', q(phase['source_error']) == error == F(2**S,3**n)*(x+c) and
              phase['source_precision'] == v(error))
        cross = z*g.denominator-g.numerator
        check('phase_height_bound', int(phase['cleared_source_error']) == cross and 2**v(error) <= abs(cross))
        if x.denominator == 1 and x.numerator % 2:
            Z = c.denominator*x.numerator+c.numerator
            e2, e3 = v(Z), v(Z,3)
            tau = min(n,e3)
            check('phase_shift_reduction', int(phase['shifted_numerator']) == Z and phase['shift_v2'] == e2 and
                  phase['shift_v3'] == e3 and phase['ternary_cancellation'] == tau and
                  g.denominator == c.denominator*3**(n-tau) and v(error) == S+e2)
            check('phase_unfactored_cofactor', int(phase['cofactor_away_from_2_3']) == Z//(2**e2*3**e3))
    for transition in row['last_transition']:
        c, cp = q(transition['from_center']), q(transition['to_center'])
        a, S0, B0 = word[-1], pos[-2], B(word[:-1])
        R0, R1 = F(B0+c*2**S0,3**(n-1)), F(numerator+cp*2**S,3**n)
        delta = c.denominator*cp.denominator - 3*c.numerator*cp.denominator + 2**a*cp.numerator*c.denominator
        determinant = R1.numerator*R0.denominator-R0.numerator*R1.denominator
        check('adjacent_primitive_determinant', int(transition['primitive_determinant']) == determinant and
              int(transition['integer_defect']) == delta and transition['a'] == a and
              transition['approximant_changed'] == (R1 != R0) == (delta != 0))
    return actual, certified


def maximum_cumulatives(prefix, suffix, n, s, U):
    p, end = len(prefix), n-len(suffix)
    result = [None]*(n+1)
    result[n] = s
    for i in range(n-1,end-1,-1):
        result[i] = result[i+1]-suffix[i-end]
    for i in range(end-1,p,-1):
        result[i] = min(U[i],result[i+1]-1)
    result[:p+1] = sums(prefix)
    word = [result[i+1]-result[i] for i in range(n)]
    check('independent_extremum_feasible', all(a >= 1 for a in word) and
          all(result[i] <= U[i] for i in range(n+1)))
    return word


def review_cells(cell, controls):
    r, n, s = cell['r'], cell['n'], cell['critical_total']
    L, A = 2*3**r+1, 2*3**r+3
    N = 2**L-1
    H0 = (3**A+(13 if r%2 == 0 else 29))//64
    b, z = v(H0), H0//2**v(H0)
    T0 = L+6+b
    U = [(3**(A+i)).bit_length()-1-T0 for i in range(n+1)]
    prefix, k = cell['prefix'], cell['suffix_depth']
    p, t = len(prefix), sum(prefix)
    x = F(3**p*z+B(prefix),2**t)
    check('cell_source_target', int(cell['original_target']) == N and int(cell['normalized_source']) == z and
          n == 17*L//8 and s == U[n] and p == 16 and k == 9 and cell['full_prefix_source_bits'] == t+1)
    check('cell_prefix_endpoint', x.denominator == 1 and int(cell['prefix_endpoint']) == x and cell['prefix_total'] == t)
    for a in prefix:
        check('cell_prefix_is_actual', v(3*z+1) == a)
        z = (3*z+1)//2**a
    x = int(x)
    m, u = n-p, s-t
    maximum = maximum_cumulatives(prefix,[],n,s,U)
    lam, gamma = F(3**m,2**u),F(3**(A+n),2**(T0+s))
    upper = F(B(maximum[p:]),2**u)
    low = 1+lam
    width = upper-gamma*F(7*k-1,3)-low
    left,right = lam*x+low+width/3,lam*x+low+2*width/3
    check('central_band_formula', q(cell['Lambda']) == lam and q(cell['Gamma']) == gamma and
          q(cell['upper_normalized_offset']) == upper and q(cell['central_band_width']) == width/3 and
          list(map(q,cell['central_band_endpoints'])) == [left,right] and width > 0)
    lo,hi = -((-left.numerator)//left.denominator),right.numerator//right.denominator
    eligible = [Y for Y in range(lo,hi+1) if Y >= N and Y%2 and Y%3]
    check('central_selection_count', cell['eligible_central_endpoints'] == len(eligible))
    selected = [eligible[0],eligible[(len(eligible)-1)//2],eligible[-1]]
    check('predeclared_selection', [int(row['Y']) for row in cell['cells']] == selected)
    for row,Y in zip(cell['cells'],selected):
        suffix, Z = row['suffix'], int(row['suffix_start'])
        check('cell_suffix_shape', len(suffix) == k and q(row['offset_from_linear_endpoint']) == Y-lam*x)
        endpoint = Z
        for a in suffix:
            check('cell_suffix_actual_guard', v(3*endpoint+1) == a and endpoint >= Y >= N)
            endpoint = (3*endpoint+1)//2**a
        check('cell_suffix_endpoint', endpoint == Y)
        mm,uu = m-k,u-sum(suffix)
        required = 2**uu*Z-3**mm*x
        maximum = maximum_cumulatives(prefix,suffix,n,s,U)
        lowD,highD = 3**mm-2**mm,B(maximum[p:n-k])
        check('cell_middle_numerator', row['middle_length'] == mm and row['middle_total'] == uu and
              int(row['required_middle_numerator']) == required and int(row['middle_lower']) == lowD and
              int(row['middle_upper']) == highD and lowD < required < highD)
        check('cell_no_actual_join_claim', row['all_intermediate_source_bits_verified'] is False and
              row['status'] == 'formal retained cell, not an actual joining word')
    if r == 4:
        own = {(row['family'] == 'fixed_suffix',row['p']):row for row in controls['r4']['rows']}
        for cert in cell['J71_certificates']:
            key = (cert['fixed_suffix'],cert['prefix'])
            expected = own[key]
            base = own[(cert['fixed_suffix'],16)]
            check('frozen_J71_exact_margin', q(cert['upper_endpoint_minus_Y']) == q(expected['upper_margin']) and
                  cert['excluded'] == expected['upper_excludes'] and cert['complete_source_bits'] == expected['source_bits'])
            check('frozen_J71_exact_loss', q(cert['loss_from_prefix16']) == q(base['upper_margin'])-q(expected['upper_margin']))


def review_labelled(row):
    z, word = int(row['source']), row['word']
    labels, x, numerator, S = list(map(q,row['labels'])), z, 0, 0
    states, edges, rationals, runs = {x}, set(), set(), []
    previous, changes = None, 0
    for i,c in enumerate(labels):
        R = F(numerator+c*2**S,3**i)
        rationals.add(R)
        if R != previous:
            det = None if previous is None else R.numerator*previous.denominator-previous.numerator*R.denominator
            runs.append((i,R,det,v(z+R)))
        if i < len(word):
            a,cp = word[i],labels[i+1]
            check('labelled_actual_step', v(3*x+1) == a)
            xp = (3*x+1)//2**a
            check('labelled_original_guard', xp >= z)
            edges.add((x,xp,a,c,cp))
            states.add(xp)
            changes += int(1+2**a*cp-3*c != 0)
            numerator,S,x = 3*numerator+2**S,S+a,xp
        previous = R
    check('labelled_count_distinctions', row['transition_visits'] == len(word) and
          row['nonzero_defects'] == changes and row['distinct_completed_rationals'] == len(rationals) and
          row['distinct_labelled_state_edges'] == len(edges) and row['distinct_states'] == len(states))
    check('labelled_change_count', len(row['completion_changes']) == len(runs))
    for item,(i,R,det,precision) in zip(row['completion_changes'],runs):
        check('labelled_change_record', item['first_checkpoint'] == i and q(item['R']) == R and
              q(item['source_completion']) == -R and int(item['height']) == H(R) and
              item['source_precision'] == precision and
              item['primitive_determinant_from_previous'] == (None if det is None else str(det)))
    if row['name'].startswith('shadow'):
        check('shadow_one_completed_rational', rationals == {F(5)} and changes == 0)
    elif row['name'].startswith('reset'):
        check('reset_two_completed_rationals', rationals == {F(1),F(11,3)} and changes == 1)
    else:
        check('cycle_repeated_edge_distinct_chronological_completions', len(states) == len(edges) == 1 and
              len(word) == changes == 16 and len(rationals) == 17)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--benchmark',type=Path,required=True)
    parser.add_argument('--controls',type=Path,default=Path(__file__).with_name('control_receipt.json'))
    parser.add_argument('--receipt',type=Path,default=Path(__file__).with_name('benchmark_comparison_receipt.json'))
    args = parser.parse_args()
    files = {name:args.benchmark/name for name in ('build_benchmark.py','benchmark_records.json','benchmark_receipt.json')}
    hashes = {name:sha256(path.read_bytes()).hexdigest() for name,path in files.items()}
    payload = json.loads(files['benchmark_records.json'].read_text())
    receipt = json.loads(files['benchmark_receipt.json'].read_text())
    controls = json.loads(args.controls.read_text())
    check('benchmark_hash_binding', receipt['driver_sha256'] == hashes['build_benchmark.py'] and
          receipt['records_sha256'] == hashes['benchmark_records.json'])
    check('passing_input_receipts', receipt['status'] == payload['status'] == controls['status'] == 'passed')
    records = payload['prefix_records']
    check('declared_counts', len(records) == receipt['prefix_records'] == 79 and
          sum(len(x['cells']) for x in payload['carry_cells']) == receipt['predeclared_central_cells'] == 6)
    actual_count, certified = 0,[0,0]
    for row in records:
        if row['name'].startswith(('r4_actual:', 'r4_formal_J71:')):
            source_control = controls['r4']['source']
        elif row['name'].startswith('r5_actual:'):
            source_control = controls['r5_survivor']['source']
        else:
            source_control = None
        if source_control is not None:
            check('frozen_source_vs_original_target', int(row['source']) == int(source_control['z']) and
                  int(row['original_target']) == int(source_control['N']))
        actual,c = review_prefix(row)
        actual_count += int(actual)
        certified = [a+b for a,b in zip(certified,c)]
    indexed = {row['name']:row for row in records}
    check('unique_record_names',len(indexed) == len(records))
    formal17 = indexed['r4_formal_J71:n17']
    check('terminal_oddness_negative_control', formal17['actual_prefix'] is False and
          formal17['division_total'] == 52 and q(formal17['endpoint']).denominator == 1 and
          q(formal17['endpoint']).numerator % 2 == 0 and formal17['shortcut_precision_bits'] == 53)
    formal = indexed['r4_formal_J71:n346']
    check('formal_precision_baseline', formal['first_invalid_odd_checkpoint'] == controls['formal_nearword']['first_bad_odd_checkpoint'] == 17 and
          formal['tree']['source_precision'] == controls['formal_nearword']['source_precision'] == 52 and
          formal['shortcut_precision_bits'] == controls['formal_nearword']['required_final_source_precision'] == 640 and
          q(formal['endpoint']).denominator == 2**587)
    survivor, baseline = indexed['r5_actual:n660'],controls['r5_survivor']
    check('r5_exact_survivor', survivor['division_total'] == baseline['total'] == 1327 and
          survivor['shortcut_precision_bits'] == baseline['source_bits'] == 1328 and
          q(survivor['endpoint']) == int(baseline['endpoint']) and int(survivor['ordered_numerator']) == int(baseline['prefix_offset']) and
          survivor['word'] == baseline['valuation_word'])
    z,N = int(survivor['source']),int(survivor['original_target'])
    x = int(q(survivor['endpoint']))
    linear = F(3**660*z,2**1327)
    least_odd = 2*((linear.numerator//linear.denominator+1)//2)+1
    check('r5_J0_and_original_target', (x-least_odd)//2 == baseline['carry_J'] == 0 and
          N <= x < z and survivor['all_odd_checkpoints_at_least_original_target'] is True)
    for cell in payload['carry_cells']:
        review_cells(cell,controls)
    for row in payload['labelled_controls']:
        review_labelled(row)
    for name,path in files.items():
        check('inputs_unchanged_during_review',sha256(path.read_bytes()).hexdigest() == hashes[name])
    result = {'status':'passed','scope':'Independent exact finite JSON and implementation audit; no uniform theorem.',
              'reviewer_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
              'benchmark_hashes':hashes,'control_receipt_sha256':sha256(args.controls.read_bytes()).hexdigest(),
              'benchmark_assertions':receipt['total_checks'],'records_reviewed':len(records),
              'actual_records':actual_count,'formal_invalid_records':len(records)-actual_count,
              'source_minima_certified':certified[0],'address_minima_certified':certified[1],
              'source_bounds_only':actual_count-certified[0],'address_bounds_only':actual_count-certified[1],
              'central_cells':6,'labelled_controls':len(payload['labelled_controls']),
              'checks':dict(sorted(COUNTS.items())),'total_checks':sum(COUNTS.values()),
              'notes':['No benchmark module is imported or executed.',
                       'Continued-fraction candidates certify complete balanced-window reconstruction search.',
                       'Central cells are retained formal intervals; no actual middle joining word is asserted.',
                       'Positive cycle with center 1 has one labelled state edge and 17 distinct chronological completions.',
                       'The independent anchor-1/center-minus-1 cycle control is a separate completion choice.']}
    args.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('status','total_checks','records_reviewed','actual_records',
                                         'source_minima_certified','address_minima_certified','central_cells')},indent=2))


if __name__ == '__main__':
    main()
