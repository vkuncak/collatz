#!/usr/bin/env python3
"""Independent exact replay of saved cell-local switch witnesses."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

BLOCKS = Path(__file__).resolve().parent
SHARED = BLOCKS.parent/'approximation-benchmark/benchmark_records.json'
COUNTS = Counter()


def check(label,condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] += 1


def q(x):
    return F(int(x['numerator']),int(x['denominator']))


def v2(x):
    x = abs(x)
    if not x:
        return None
    return (x & -x).bit_length()-1


def pos(word):
    result = [0]
    for a in word:
        result.append(result[-1]+a)
    return result


def B(word):
    positions = pos(word)
    return sum(3**(len(word)-1-i)*2**positions[i] for i in range(len(word)))


def main():
    path = BLOCKS/'interior_blocks_receipt.json'
    fingerprint = sha256(path.read_bytes()).hexdigest()
    data = json.loads(path.read_text())
    shared = json.loads(SHARED.read_text())
    cells = {x['r']:x for x in shared['carry_cells']}
    sources = {x['r']:x for x in data['sources']}
    check('input_hash',data['script_sha256'] == sha256((BLOCKS/'check_interior_blocks.py').read_bytes()).hexdigest())
    for r,source in sources.items():
        common = cells[r]
        check('same_predeclared_cells', source['selected_Y'] == [x['Y'] for x in common['cells']] and
              source['central_count'] == common['eligible_central_endpoints'] and
              source['N'] == common['original_target'] and source['z'] == common['normalized_source'])
        check('same_prefix',source['prefix'] == common['prefix'] and source['complete_prefix_bits'] == common['full_prefix_source_bits'])
        check('same_band',list(map(q,source['central_band'])) == list(map(q,common['central_band_endpoints'])) and
              q(source['W'])/3 == q(common['central_band_width']))
        W,lam,gamma = q(source['W']),q(source['Lambda']),q(source['Gamma'])
        m,k = source['n']-source['p'],source['k']
        available = [j for j in range(1,m) if W > max(12*lam,2*gamma*j) and m >= 2*j+7*k+1]
        check('exact_q_limit',max(available) == source['q_limit_from_exact_budget'])
        check('conservative_corollary',W/(2*gamma) > F(m-14*k-9,12) and lam < F(1,12))
    for record in data['controls']:
        source = sources[record['r']]
        n,s,p,t,k = (source[x] for x in ('n','s','p','t','k'))
        L,z,N = source['L'],int(source['z']),int(source['N'])
        M,Q,Y = record['modulus'],record['switch_count'],int(record['Y'])
        U = [(3**(L+i+2)).bit_length()-1-source['T0'] for i in range(n+1)]
        lam,gamma,W = q(source['Lambda']),q(source['Gamma']),q(source['W'])
        check('theorem_hypotheses',gcd(M,6) == 1 and Q == M-1 and Q >= 1 and U[p]-t >= 1 and
              n-p >= 2*Q+7*k+1 and W > max(12*lam,2*gamma*Q) and lam <= F(1,12))
        check('prescribed_original_cell',str(Y) in source['selected_Y'] and Y >= N and Y%2 and Y%3)
        suffix = record['suffix']
        states = list(map(int,record['exact_backward_states']))
        check('suffix_endpoints',states[0] == Y and states[-1] == int(record['exact_backward_source']) and len(states) == k+1)
        reverse_total = 0
        for j,(old,new,a) in enumerate(zip(states,states[1:],reversed(suffix)),1):
            reverse_total += a
            check('suffix_actual_guard',new >= old >= N and new%2 and new%3 and 3*new+1 == 2**a*old and v2(3*new+1) == a)
            check('suffix_coefficient_guard',s-reverse_total <= U[n-j] and 2*j <= reverse_total <= 5*j)
        base = record['base_word']
        check('reserved_slots',base[:p] == source['prefix'] and base[p:p+2*Q] == [1,2]*Q and base[-k:] == suffix)
        target = 2**s*Y-3**n*z
        base_B = B(base)
        check('required_numerator',target == int(record['required_B']))
        gap0 = F(base_B-target,2**s)
        check('interpolation_upper_nearword',0 <= gap0 < gamma/6)
        delta = [2**(t+3*j+1)*3**(n-p-2*j-2) for j in range(Q)]
        diameter = F(sum(delta),2**s)
        check('exact_diameter',diameter == q(record['diameter']) == 2*lam*(1-F(8,9)**Q) and gamma/6+diameter < F(1,2))
        residues = {0}
        sizes = [1]
        for increment in delta:
            check('unit_increment',gcd(increment,M) == 1)
            old = len(residues)
            residues |= {(a+increment)%M for a in residues}
            check('subset_growth',len(residues) >= min(M,old+1))
            sizes.append(len(residues))
        check('all_modulus_classes',residues == set(range(M)) and sizes == record['subset_sizes'])
        check('triangular_source_bits',[v2(a) for a in delta] == [t+3*j+1 for j in range(Q)] and t+3*(Q-1)+1 < s+1)
        # Reconstruct the reserved maximum backwards, then apply the saved
        # chronological lowering steps. The terminal suffix stays fixed.
        positions = [None]*(n+1)
        positions[n] = s
        for i in range(n-1,n-k-1,-1):
            positions[i] = positions[i+1]-suffix[i-(n-k)]
        for i in range(n-k-1,p+2*Q,-1):
            positions[i] = min(U[i],positions[i+1]-1)
        positions[:p+2*Q+1] = pos(source['prefix']+[1,2]*Q)
        maxword = [positions[i+1]-positions[i] for i in range(n)]
        check('reserved_max_above_target',B(maxword) > target)
        previous_index = p+2*Q
        for index,old,new in record['interpolation_changes']:
            check('chronological_interpolation',previous_index < index < n-k and positions[index] == old and
                  positions[index-1] < new <= old)
            positions[index] = new
            previous_index = index
        check('saved_interpolation_word',[positions[i+1]-positions[i] for i in range(n)] == base)
        for sample in record['samples']:
            mask = int(sample['switch_mask'])
            word = list(base)
            for j in range(Q):
                if (mask>>j)&1:
                    word[p+2*j:p+2*j+2] = [2,1]
            check('saved_switched_word',word == sample['word'] and mask < 2**Q)
            cumulative = pos(word)
            number = B(word)
            check('switch_affine_identity',number == int(sample['B']) == base_B+sum(a for j,a in enumerate(delta) if (mask>>j)&1))
            check('full_word_guards',len(word) == n and sum(word) == s and min(word) >= 1 and
                  all(a <= b for a,b in zip(cumulative,U)))
            gap = F(number-target,2**s)
            check('saved_half_unit_cell',gap == q(sample['gap']) and 0 < gap < gamma/6+diameter < F(1,2))
            check('prefix_and_suffix_congruences',(number-target)%2**(t+1) == 0 and (number-target)%3**k == 0)
            check('full_source_rejected',sample['complete_source_filter'] is False and
                  (number-target)%2**(s+1) != 0 and sample['source_bits_matched'] == v2(number-target))
            if sample['name'] == 'required_residue':
                check('required_auxiliary_residue',(number-target)%M == 0)
            state = F(z)
            for a in word:
                state = (3*state+1)/2**a
                check('formal_original_target',state > N)
            check('formal_endpoint',state-Y == gap)
    # Finite modular calibration of the proven progression. Nested powers
    # are evaluated modulo their exact power-of-two periods.
    base_H = (3**165+13)//64
    mod = 2**59
    progression = []
    for j in (0,1,2,3,17):
        parameter = 2+2**53*j
        exponent = pow(9,parameter,2**56)
        numerator = (27*pow(9,exponent,mod)+13)%mod
        check('progression_integer_checkpoint',numerator%64 == 0)
        checkpoint = numerator//64
        check('progression_prefix_precision',checkpoint == base_H%2**53 and v2(checkpoint) == 1 and
              (checkpoint//2)%2**52 == (base_H//2)%2**52)
        progression.append(j)
    check('unchanged_block_receipt',sha256(path.read_bytes()).hexdigest() == fingerprint)
    result = {'status':'passed','scope':'Independent finite witness replay plus separately reviewed general theorem.',
              'reviewer_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
              'block_receipt_sha256':fingerprint,'block_driver_sha256':data['script_sha256'],
              'shared_records_sha256':sha256(SHARED.read_bytes()).hexdigest(),
              'block_assertions':sum(data['counts'].values()),'controls':len(data['controls']),
              'sample_words':sum(len(c['samples']) for c in data['controls']),
              'progression_parameters_sampled':progression,
              'checks':dict(sorted(COUNTS.items())),'total_checks':sum(COUNTS.values())}
    out = Path(__file__).with_name('block_comparison_receipt.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('status','total_checks','block_assertions','controls','sample_words')},indent=2))


if __name__ == '__main__':
    main()
