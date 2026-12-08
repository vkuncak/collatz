#!/usr/bin/env python3
"""Small independent replay of the frozen common-benchmark controls.

Only JSON witnesses are read from the repository. No repository verifier is
imported or executed. Decisions use integer/Fraction arithmetic throughout.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

PINNED = {
    'research_directions/residual-parameter-cylinders/receipt.json':
        '9e7696fa37c729b185529f0add11af4f4a41a685a2122cd6a23f9904220fb22d',
    'research_directions/separated-block-arithmetic/r4_j71_short_certificates.json':
        'dd98b460e9c3947c73d007faa654a429ff43eb391a15e24125fedd41d7908376',
    'research_directions/residual-carry-lifting/beatty_carry_pruning_receipt.json':
        'ef3186aca6bc0879521e867c1b859f2786954918369cd8413d5a88422b4fd821',
}
CUTS = [16, 18, 19, 31, 32]
SHADOW_PARAMETERS = [1, 2, 4, 8]
RESET_PARAMETERS = [0, 1, 2, 4, 8]
COUNTS = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] += 1


def valuation(n, prime=2):
    n = abs(n)
    if not n:
        return None
    e = 0
    while n % prime == 0:
        n //= prime
        e += 1
    return e


def valuation_q(q, prime=2):
    q = F(q)
    if not q:
        return None
    return valuation(q.numerator, prime) - valuation(q.denominator, prime)


def exact(q):
    q = F(q)
    return {'numerator': str(q.numerator), 'denominator': str(q.denominator)}


def unexact(d):
    return F(int(d['numerator']), int(d['denominator']))


def enclosure(q, places=12):
    q = F(q)
    low = q.numerator * 10**places // q.denominator
    return {'places': places, 'lower_scaled': str(low), 'upper_scaled': str(low + 1)}


def prefix_sums(word):
    result = [0]
    for a in word:
        result.append(result[-1] + a)
    return result


def offset(word):
    """Weighted sum, independent of the step-by-step affine update."""
    S = prefix_sums(word)
    return sum(3**(len(word)-1-i) * 2**S[i] for i in range(len(word)))


def odd_rows(z, length):
    rows = [{'i': 0, 'a': None, 'S': 0, 'B': 0, 'y': z}]
    for i in range(1, length + 1):
        old = rows[-1]
        a = valuation(3*old['y'] + 1)
        y = (3*old['y'] + 1) // 2**a
        S, B = old['S'] + a, 3*old['B'] + 2**old['S']
        check('actual_positive_odd_endpoint', y > 0 and y % 2 == 1)
        check('actual_affine_identity', 3**i*z + B == 2**S*y)
        check('terminal_odd_source_bit', (3**i*z+B-2**S) % 2**(S+1) == 0)
        rows.append({'i': i, 'a': a, 'S': S, 'B': B, 'y': y})
    return rows


def residual(r):
    L = 2*3**r + 1
    N = 2**L - 1
    c = 13 if r % 2 == 0 else 29
    A = L + 2
    check('canonical_checkpoint_integrality', (3**A+c) % 64 == 0)
    H = (3**A+c)//64
    b = valuation(H)
    z, T0 = H//2**b, L+6+b
    x = N
    for _ in range(T0):
        x = (3*x+1)//2 if x % 2 else x//2
        check('canonical_original_target_guard', x >= N)
    check('canonical_actual_endpoint', x == z)
    return {'r': r, 'L': L, 'N': N, 'A': A, 'b': b, 'z': z, 'T0': T0}


def caps(data, n):
    return [(3**(data['A']+i)).bit_length()-1-data['T0'] for i in range(n+1)]


def verify_shortcut_guards(rows, target, limit):
    first_descent = None
    for i in range(1, limit+1):
        prev, row = rows[i-1], rows[i]
        for j in range(1, row['a']+1):
            y = (3*prev['y']+1)//2**j
            if y < target and first_descent is None:
                first_descent = prev['S']+j
    return first_descent


def extrema(data, actual, p, n, total, suffix, endpoint):
    """Build the largest middle cumulatives backwards from the terminal total."""
    k, v = len(suffix), sum(suffix)
    m, u = n-p-k, total-actual[p]['S']-v
    terminal = F(endpoint)
    for a in reversed(suffix):
        terminal = (2**a*terminal-1)/3
    check('suffix_lifts_to_odd_integer', terminal.denominator == 1 and terminal.numerator % 2 == 1)
    Z = int(terminal)
    if suffix:
        replay = odd_rows(Z, len(suffix))
        check('suffix_exact_valuations', [row['a'] for row in replay[1:]] == suffix)
        check('suffix_actual_endpoint', replay[-1]['y'] == endpoint)
        check('suffix_original_target_guard',
              verify_shortcut_guards(replay, data['N'], len(suffix)) is None)
    x, Sp = actual[p]['y'], actual[p]['S']
    U = caps(data, n)
    high = [0]*(m+1)
    high[m] = u
    for j in range(m-1, 0, -1):
        high[j] = min(U[p+j]-Sp, high[j+1]-1)
    low = list(range(m)) + [u]
    baseword = [row['a'] for row in actual[1:p+1]]
    results = []
    for coordinates in [low, high]:
        middle = [coordinates[j+1]-coordinates[j] for j in range(m)]
        word = baseword+middle+suffix
        S = prefix_sums(word)
        check('extremal_word_shape', len(word) == n and S[-1] == total and min(word) >= 1)
        check('extremal_original_barriers', all(S[i] <= U[i] for i in range(n+1)))
        Bmid, B = offset(middle), offset(word)
        check('three_block_offset_identity', B == 3**(m+k)*actual[p]['B'] +
              3**k*2**Sp*Bmid + 2**(Sp+u)*offset(suffix))
        value, recurrence_B, running_S = F(data['z']), 0, 0
        for a in word:
            recurrence_B = 3*recurrence_B + 2**running_S
            running_S += a
            value = (3*value+1)/2**a
            check('formal_extreme_original_target_guard', value >= data['N'])
        check('independent_weighted_offset', recurrence_B == B)
        results.append((Bmid, B, value-endpoint, S))
    D = 2**u*Z - 3**m*x
    target = 2**total*endpoint - 3**n*data['z']
    for Bmid, B, margin, _ in results:
        check('middle_full_margin_identity', margin == F(B-target,2**total) ==
              F(3**k*(Bmid-D),2**(u+v)))
    for c in [F(1), F(5), F(-data['N']), F(5,3)]:
        a, d = c.numerator, c.denominator
        Kmax = d*results[1][1]+a*(2**total-3**n)
        Kreq = d*target+a*(2**total-3**n)
        check('center_defect_same_discrepancy', Kmax-Kreq == d*2**total*results[1][2])
    return {'p': p, 'source_bits': Sp+1, 'prefix_total': Sp,
            'prefix_endpoint': str(x), 'prefix_offset': str(actual[p]['B']),
            'n': n, 's': total, 'suffix': suffix, 'suffix_start': str(Z),
            'middle_length': m, 'middle_total': u, 'required_middle': str(D),
            'minimum_middle': str(results[0][0]), 'maximum_middle': str(results[1][0]),
            'required_full_offset': str(target), 'maximum_full_offset': str(results[1][1]),
            'lower_margin': exact(results[0][2]), 'upper_margin': exact(results[1][2]),
            'upper_enclosure': enclosure(results[1][2]),
            'interval_contains_endpoint': results[0][2] <= 0 <= results[1][2],
            'upper_excludes': results[1][2] < 0,
            'maximum_positions': results[1][3]}


def r4_controls(data, frozen, witness):
    n, total = 346, 639
    actual = odd_rows(data['z'], 32)
    check('r4_actual_prefix', [r['a'] for r in actual[1:17]] ==
          [4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1])
    check('r4_prefix_original_target_guard', verify_shortcut_guards(actual, data['N'],32) is None)
    check('r4_frozen_source', data['z'] == int(frozen['normalized_source']) and
          data['N'] == int(frozen['N']) and (data['L'],data['T0']) == (163,170))
    Y = int(witness['endpoint_Y'])
    suffix = witness['suffix_valuations']
    check('frozen_suffix_shape', suffix == [2,2,4,1,1,2,3,2,2])
    leading_floor = 3**n*data['z']//2**total
    Y0 = 2*((leading_floor+1)//2)+1
    check('r4_carry_label', Y == Y0+2*71)
    rows=[]
    for name, tail in [('fixed_suffix',suffix),('endpoint_only',[])]:
        for p in CUTS:
            row=extrema(data,actual,p,n,total,tail,Y)
            row['family']=name
            if p < len(frozen[name]['all_prefix_margins']):
                old=frozen[name]['all_prefix_margins'][p]
                check('frozen_margin_exact_match', unexact(row['upper_margin']) ==
                      unexact(old['upper_endpoint_minus_Y']))
                check('frozen_lower_exact_match', unexact(row['lower_margin']) ==
                      unexact(old['lower_endpoint_minus_Y']))
                check('frozen_source_bits_match', row['source_bits'] == old['source_bits'])
            rows.append(row)
        chosen={row['p']:row for row in rows if row['family']==name}
        before,after=(18,19) if tail else (31,32)
        check('preceding_nonexclusion', chosen[before]['interval_contains_endpoint'])
        check('short_exclusion', chosen[after]['upper_excludes'])
        b0, b1=chosen[16],chosen[after]
        loss=int(b0['maximum_full_offset'])-int(b1['maximum_full_offset'])
        weighted=sum(3**(n-1-i)*(2**b0['maximum_positions'][i]-2**actual[i]['S'])
                     for i in range(17,after+1))
        check('weighted_prefix_loss', loss==weighted and loss>
              int(b0['maximum_full_offset'])-int(b0['required_full_offset']))
    return {'source':{k:str(v) if k in ['N','z'] else v for k,v in data.items()},
            'actual_valuations':[x['a'] for x in actual[1:]], 'candidate_Y':str(Y),
            'zero_carry_Y0':str(Y0),'rows':rows}


def formal_control(data, witness):
    word=[a for a,count in witness['formal_word_rle'] for _ in range(count)]
    check('frozen_word_sha',sha256(json.dumps(word,separators=(',',':')).encode()).hexdigest()==
          witness['formal_word_sha256'])
    check('formal_word_shape',len(word)==346 and sum(word)==639)
    x=F(data['z']); B=S=0; first_bad=None; first_fraction=None
    U=caps(data,len(word)); selected=[]
    for j,a in enumerate(word,1):
        B,S=3*B+2**S,S+a
        x=(3*x+1)/2**a
        good=x.denominator==1 and x.numerator>0 and x.numerator%2==1
        if not good and first_bad is None:first_bad=j
        if x.denominator!=1 and first_fraction is None:first_fraction=j
        check('formal_affine_identity',x==F(3**j*data['z']+B,2**S))
        check('formal_original_target_guard',x>=data['N'] and S<=U[j])
        defect=3**j*data['z']+B-2**S
        if j>=17:check('formal_frozen_source_defect',valuation(defect)==52)
        if j in [16,17,18,19,346]:
            selected.append({'i':j,'S':S,'required_source_bits':S+1,
                             'full_source_filter':defect%2**(S+1)==0,
                             'endpoint':exact(x),'defect_v2':valuation(defect)})
    check('formal_odd_failure',first_bad==17 and first_fraction==18)
    check('formal_denominator_debt',x.denominator==2**587)
    bits=[bit for a in word for bit in [1]+[0]*(a-1)]
    y=F(data['z']); wrong=None; fractional=None
    for h,bit in enumerate(bits):
        if wrong is None and (y.denominator!=1 or y.numerator%2!=bit):wrong=h
        y=((3*y+1) if bit else y)/2
        if fractional is None and y.denominator!=1:fractional=h+1
    check('formal_binary_failure',wrong==52 and fractional==53 and y==x)
    gap=x-int(witness['endpoint_Y'])
    check('frozen_formal_gap',gap==F(int(witness['gap_numerator_over_2_to_s']),2**639))
    check('formal_gap_enclosure',F(27321,10**6)<gap<F(27322,10**6))
    # The first bad checkpoint passes the incomplete integrality test but not the odd bit.
    j17=next(row for row in selected if row['i']==17)
    check('terminal_bit_is_essential',j17['S']==52 and j17['defect_v2']==52 and
          not j17['full_source_filter'] and unexact(j17['endpoint']).denominator==1)
    return {'first_bad_odd_checkpoint':first_bad,'first_fractional_odd_checkpoint':first_fraction,
            'first_wrong_binary_input':wrong,'first_fractional_binary_output':fractional,
            'source_precision':52,'required_final_source_precision':640,
            'final_denominator_power_of_two':587,'endpoint_gap':exact(gap),
            'selected_checkpoints':selected,'actual_orbit_permission_after_checkpoint16':False}


def r5_control(data, frozen):
    rows=odd_rows(data['z'],661); row=rows[660]
    U=caps(data,661)
    check('r5_survives_original_target',verify_shortcut_guards(rows,data['N'],660) is None)
    check('r5_barriers',all(x['S']<=U[x['i']] for x in rows[:661]))
    check('r5_critical_checkpoint',row['S']==1327 and U[660]==1327 and data['N']<row['y']<2*data['N'])
    leading=F(3**660*data['z'],2**row['S'])
    Y0=2*((leading.numerator//leading.denominator+1)//2)+1
    check('r5_zero_carry',row['y']==Y0)
    old=frozen['actual_residual_audit']['witnesses']['5']
    check('r5_frozen_endpoint',row['y']==int(old['endpoint']) and data['z']==int(old['source']))
    check('r5_distinguishes_source_and_target',row['y']<data['z'] and row['y']>data['N'])
    first_short=verify_shortcut_guards(rows,data['N'],661)
    check('r5_next_descent',rows[661]['y']<data['N'] and rows[661]['S']==1330 and first_short==1329)
    return {'source':{k:str(v) if k in ['N','z'] else v for k,v in data.items()},
            'n':660,'total':1327,'source_bits':1328,'slack':0,'carry_J':0,
            'endpoint':str(row['y']),'prefix_offset':str(row['B']),
            'endpoint_over_original_target':exact(F(row['y'],data['N'])),
            'endpoint_over_original_target_enclosure':enclosure(F(row['y'],data['N'])),
            'endpoint_below_normalized_source':True,'all_original_target_guards':True,
            'valuation_word':[r['a'] for r in rows[1:661]],
            'objective_n':17*data['L']//8,'first_odd_descent':661,
            'first_shortcut_descent_residual_time':first_short,
            'first_shortcut_descent_original_time':data['T0']+first_short}


def phase_control(source, word, labels):
    rows=odd_rows(source,len(word)+1)
    check('phase_actual_word',[r['a'] for r in rows[1:-1]]==word)
    check('phase_exit',rows[-1]['a']==3)
    check('phase_original_target_guard',verify_shortcut_guards(rows,source,len(word)) is None)
    completions=[]; defects=[]
    for j,c in enumerate(labels):
        row=rows[j]
        completions.append(F(row['B']+c*2**row['S'],3**j))
        if j<len(word):defects.append(1+2**word[j]*labels[j+1]-3*c)
    return rows,completions,defects


def small_controls():
    shadows=[];resets=[]
    for k in SHADOW_PARAMETERS:
        z=2**(3*k+1)-5; word=[1,2]*k; labels=[5 if j%2==0 else 7 for j in range(2*k+1)]
        rows,R,D=phase_control(z,word,labels)
        check('shadow_single_completion',set(R)=={F(5)} and set(D)=={0})
        check('shadow_budget',sum(word)==valuation(z+5)-1==3*k)
        check('shadow_endpoint',rows[-2]['y']==2*9**k-5)
        shadows.append({'k':k,'source':str(z),'odd_transitions':2*k,'total':3*k,
                        'initial_precision':3*k+1,'distinct_completions':1,
                        'zero_defects':True,'exit_valuation':3})
    for k in RESET_PARAMETERS:
        z=(2**(6*k+5)-11)//3; blocks=2*k+1; word=[1]+[1,2]*blocks
        labels=[1]+[5 if j%2==0 else 7 for j in range(2*blocks+1)]
        rows,R,D=phase_control(z,word,labels)
        x=rows[1]['y']
        check('reset_binary_pattern',bin(z)[2:]==('10'*(3*k)+'0111').lstrip('0'))
        check('reset_precisions',(valuation(z+1),valuation(x+1),valuation(x+5))==(3,2,6*k+4))
        check('reset_two_completions',R[0]==1 and set(R[1:])=={F(11,3)})
        check('reset_single_nonzero_defect',D[0]==8 and all(d==0 for d in D[1:]))
        check('reset_budget',sum(word)==3+(6*k+2)-1==6*k+4)
        resets.append({'k':k,'source':str(z),'switch_state':str(x),'initial_precision':3,
                       'incoming_precision':2,'outgoing_precision':6*k+4,
                       'reset_gain':6*k+2,'distinct_completions':2,'nonzero_defects':1})
    cycle=odd_rows(1,12)
    check('cycle_repeats',[r['y'] for r in cycle]==[1]*13 and [r['a'] for r in cycle[1:]]==[2]*12)
    check('cycle_completion',all(F(2**r['S']-r['B'],3**r['i'])==1 for r in cycle))
    # Short-cut source three supplies the address orientation control.
    states=[3];P=B=s=0;small=[]
    for k in range(6):
        mod=2**k; b=(-3*P)%mod or mod
        if b%3==0:b+=mod
        anchor=(b+3*P)//mod
        g=F(mod*anchor-B,3**s)
        small.append({'k':k,'b':b,'g':exact(g),'anchor':anchor})
        if k<5:
            bit=states[-1]%2
            P+=bit*mod
            if bit:B=3*B+mod;s+=1
            states.append((3*states[-1]+1)//2 if bit else states[-1]//2)
    check('small_actual_path',states==[3,5,8,4,2,1])
    check('small_index_orientation',[r['b'] for r in small]==[1,1,7,7,7,23])
    check('small_approximants',[unexact(r['g']) for r in small]==[F(1),F(1),F(11,9),F(11,9),F(11,9),F(3)])
    check('small_zero_tail_distinction',F(-B,3**s)==F(-5,9) and F(2**5-B,3**s)==3)
    return {'shadow_parameters':SHADOW_PARAMETERS,'shadows':shadows,
            'reset_parameters':RESET_PARAMETERS,'resets':resets,
            'positive_cycle':{'odd_transitions':12,'distinct_states':1,'distinct_anchor1_completions':1,
                              'center_for_chronological_completion':-1,
                              'positive_center_theorems_applicable':False},
            'source_three':small,'source_three_zero_tail':exact(F(-5,9))}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--repo',type=Path,required=True)
    parser.add_argument('--output-dir',type=Path,default=Path(__file__).resolve().parent)
    args=parser.parse_args();inputs={}
    for rel,digest in PINNED.items():
        content=(args.repo/rel).read_bytes()
        check('pinned_input',sha256(content).hexdigest()==digest)
        inputs[rel]=json.loads(content)
    source=inputs['research_directions/residual-parameter-cylinders/receipt.json']
    witness=next(w for w in source['witnesses'] if w['name']=='r4_J71_depth9_cross_branch')
    data4=residual(4);data5=residual(5)
    result={'status':'passed','scope':'Finite common-benchmark controls; no new carry exclusion or uniform theorem.',
            'arithmetic':'integers and reduced fractions.Fraction; no floating-point decisions',
            'pinned_inputs':PINNED,'driver_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
            'r4':r4_controls(data4,inputs['research_directions/separated-block-arithmetic/r4_j71_short_certificates.json'],witness),
            'formal_nearword':formal_control(data4,witness),
            'r5_survivor':r5_control(data5,inputs['research_directions/residual-carry-lifting/beatty_carry_pruning_receipt.json']),
            'small_controls':small_controls()}
    result['checks']=dict(sorted(COUNTS.items()));result['total_checks']=sum(COUNTS.values())
    args.output_dir.mkdir(parents=True,exist_ok=True)
    output=args.output_dir/'control_receipt.json'
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':'passed','total_checks':result['total_checks'],
                      'r4_rows':len(result['r4']['rows']),'r5_J':0,
                      'formal_first_bad_odd_checkpoint':17,'output':str(output)},indent=2))


if __name__=='__main__':
    main()
