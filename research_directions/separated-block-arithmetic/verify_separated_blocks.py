#!/usr/bin/env python3
"""Exact short carry exclusions and finite controls of modular saturation.

This uses only the first 32 actual odd transitions of the normalized r=4
source. No later trajectory or termination fact is an input to a certificate.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json

parser = argparse.ArgumentParser()
parser.add_argument('--repo', type=Path)
parser.add_argument('--output-dir', type=Path, default=Path(__file__).resolve().parent)
args = parser.parse_args()
repo = args.repo
if repo is None:
    repo = next((p for p in Path(__file__).resolve().parents if (p/'research_report').is_dir()), None)
if repo is None:
    parser.error('--repo is required outside a repository checkout')
out = args.output_dir
out.mkdir(parents=True, exist_ok=True)
counts = Counter()

def check(condition, category):
    counts[category] += 1
    if not condition:
        raise AssertionError(category)

def v2(n):
    n = abs(n)
    if not n:
        raise ValueError('v2(0) is not finite')
    return (n & -n).bit_length()-1

def sums(word):
    values=[0]
    for a in word:
        values.append(values[-1]+a)
    return values

def numerator(word):
    total=0
    value=0
    for a in word:
        value=3*value+(1<<total)
        total+=a
    return value

def independent_numerator(word):
    positions=sums(word)
    return sum(3**(len(word)-1-i)*(1<<positions[i]) for i in range(len(word)))

def as_word(positions):
    return [b-a for a,b in zip(positions,positions[1:])]

def fraction_data(x):
    x=Fraction(x)
    return {'numerator':str(x.numerator),'denominator':str(x.denominator)}

def enclosure(x,places=12):
    x=Fraction(x)
    scale=10**places
    lo=(x.numerator*scale)//x.denominator
    check(Fraction(lo,scale)<=x<Fraction(lo+1,scale),'rational_enclosure')
    return {'places':places,'lower_scaled':str(lo),'upper_scaled':str(lo+1)}

input_path=repo/'research_directions/trajectory-bridges/comparative_trace_receipt.json'
old=json.loads(input_path.read_text())
r=4
L=2*3**r+1
N=2**L-1
A=L+2
H=(3**A+13)//64
check((3**A+13)%64==0,'source')
b=v2(H)
z=H>>b
T0=L+6+b
n=17*L//8
s=(3**(A+n)).bit_length()-1-T0
U=[(3**(A+i)).bit_length()-1-T0 for i in range(n+1)]
check((L,b,T0,n,s)==(163,1,170,346,639),'source')
check(z==int(old['source']['normalized_source_z']),'source')
check(N==int(old['source']['N']),'source')

x=N
for _ in range(T0):
    x=(3*x+1)//2 if x%2 else x//2
    check(x>=N,'canonical_prefix_guard')
check(x==z,'canonical_prefix')
actual=[z]
word=[]
for i in range(32):
    value=3*actual[-1]+1
    a=v2(value)
    word.append(a)
    actual.append(value>>a)
    check(actual[-1]%2==1,'actual_prefix')
    check(actual[-1]>=N,'actual_prefix')
S=sums(word)
check(word[:16]==[4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1],'actual_prefix')
check(word[16:19]==[2,1,1],'actual_prefix')
check((S[16],S[19],S[32])==(51,55,82),'actual_prefix')
for p in range(33):
    B=numerator(word[:p])
    check(3**p*z+B==(1<<S[p])*actual[p],'actual_prefix_identity')
    check(S[p]<=U[p],'actual_prefix_guard')
    check((3**p*z+B-(1<<S[p]))%(1<<(S[p]+1))==0,'source_precision')

suffix=old['suffix_and_middle']['suffix']
Y=int(old['suffix_and_middle']['endpoint_Y'])
Z=int(old['suffix_and_middle']['suffix_start_Z'])
check(suffix==[2,2,4,1,1,2,3,2,2],'suffix')
check(len(suffix)==9 and sum(suffix)==19,'suffix')
check((1<<19)*Y-3**9*Z==numerator(suffix),'suffix')
zz=Z
for a in suffix:
    check(v2(3*zz+1)==a,'suffix')
    zz=(3*zz+1)>>a
    check(zz>=N,'suffix')
check(zz==Y,'suffix')
target=(1<<s)*Y-3**n*z

def maximum(p, fixed_suffix):
    k=len(fixed_suffix)
    end=n-k
    end_total=s-sum(fixed_suffix)
    positions=S[:p+1]+[min(U[i],end_total-end+i) for i in range(p+1,end)]+[end_total]
    for a in fixed_suffix:
        positions.append(positions[-1]+a)
    values=as_word(positions)
    check(len(values)==n and sum(values)==s,'extremal_shape')
    check(all(a>=1 for a in values),'extremal_shape')
    check(all(positions[i]<=U[i] for i in range(n+1)),'extremal_guards')
    check(values[:p]==word[:p],'extremal_prefix')
    if k:
        check(values[-k:]==fixed_suffix,'extremal_suffix')
    B=numerator(values)
    check(B==independent_numerator(values),'numerator_reconstruction')
    return {'word':values,'positions':positions,'B':B,'margin':Fraction(B-target,1<<s)}

def certificate(fixed_suffix, first):
    rows=[]
    maxima=[]
    for p in range(first+1):
        item=maximum(p,fixed_suffix)
        end=n-len(fixed_suffix)
        end_total=s-sum(fixed_suffix)
        minimum_positions=S[:p+1]+[S[p]+i-p for i in range(p+1,end)]+[end_total]
        for a in fixed_suffix:
            minimum_positions.append(minimum_positions[-1]+a)
        minword=as_word(minimum_positions)
        check(all(a>=1 for a in minword),'minimal_shape')
        check(all(minimum_positions[i]<=U[i] for i in range(n+1)),'minimal_guards')
        lower_margin=Fraction(numerator(minword)-target,1<<s)
        check(lower_margin<0,'lower_interval_nonexclusion')
        maxima.append(item)
        rows.append({'prefix_length':p,'source_bits':S[p]+1,
                     'lower_endpoint_minus_Y':fraction_data(lower_margin),
                     'upper_endpoint_minus_Y':fraction_data(item['margin']),
                     'enclosure':enclosure(item['margin'])})
        check((item['margin']<0)==(p==first),'first_exclusion')
    prior=maxima[first-1]
    final=maxima[first]
    p0=16
    base=maxima[p0]
    loss=sum(3**(n-1-i)*((1<<base['positions'][i])-(1<<S[i]))
             for i in range(p0+1,first+1))
    check(loss==base['B']-final['B'],'exact_loss_budget')
    check(base['B']-target>=0 and loss>base['B']-target,'exact_loss_budget')
    # A rational center changes neither the sign nor the required loss.
    for center in [Fraction(1),Fraction(5),Fraction(-N),Fraction(5,3)]:
        u,d=center.numerator,center.denominator
        Kmax=d*base['B']+u*((1<<s)-3**n)
        Krequired=d*target+u*((1<<s)-3**n)
        Kfinal=d*final['B']+u*((1<<s)-3**n)
        check(Kmax-Krequired==d*(base['B']-target),'center_loss_identity')
        check(Kmax-Kfinal==d*loss,'center_loss_identity')
    return {
        'fixed_suffix':fixed_suffix,
        'first_excluding_prefix':first,
        'prefix_valuations':word[:first],
        'prefix_total':S[first],
        'source_bits_required':S[first]+1,
        'extra_source_bits_after_prefix16':S[first]-S[16],
        'preceding_prefix_upper_margin':fraction_data(prior['margin']),
        'preceding_prefix_interval_contains_Y':True,
        'preceding_prefix_upper_enclosure':enclosure(prior['margin']),
        'excluding_prefix_upper_margin':fraction_data(final['margin']),
        'excluding_prefix_upper_enclosure':enclosure(final['margin']),
        'upper_numerator':str(final['B']),
        'required_numerator':str(target),
        'strict_exclusion_integer':str(target-final['B']),
        'maximizing_word':final['word'],
        'prefix16_headroom':fraction_data(base['margin']),
        'consumed_loss':fraction_data(Fraction(loss,1<<s)),
        'consumed_loss_enclosure':enclosure(Fraction(loss,1<<s)),
        'all_prefix_margins':rows,
    }

fixed_certificate=certificate(suffix,19)
endpoint_certificate=certificate([],32)

# Exhaust small guarded completion classes and compare the sharp maximum
# and incremental loss formula to direct enumeration of every completion.
small_classes=0
small_words=0
for length in range(2,6):
    catalogue=list(product(range(1,4),repeat=length))
    for cap_extra in [0,1,2]:
        caps=[cap_extra+((3**i).bit_length()-1) for i in range(length+1)]
        guarded=[w for w in catalogue if all(v<=caps[i] for i,v in enumerate(sums(w)))]
        groups={}
        for w in guarded:
            for pfix in range(min(2,length-1)+1):
                for kfix in [0,1]:
                    if pfix+kfix>=length:continue
                    key=(sum(w),w[:pfix],w[-kfix:] if kfix else ())
                    groups.setdefault(key,[]).append(w)
        for (total,prefix0,suffix0),class_words in groups.items():
            # Enumeration bounds parts by3. Keep only classes whose exact
            # maximizing word also lies in this independently enumerated box.
            pfix=len(prefix0);end=length-len(suffix0);end_total=total-sum(suffix0)
            pos=sums(prefix0)+[min(caps[i],end_total-end+i) for i in range(pfix+1,end)]+[end_total]
            for a in suffix0:pos.append(pos[-1]+a)
            maxword=tuple(as_word(pos))
            if not all(1<=a<=3 for a in maxword):continue
            check(maxword in class_words,'small_extrema_attainment')
            M=numerator(maxword)
            check(M==max(numerator(w) for w in class_words),'small_extrema_maximum')
            for w in class_words:
                ws=sums(w)
                loss=sum(3**(length-1-i)*((1<<pos[i])-(1<<ws[i])) for i in range(length))
                check(loss>=0 and loss==M-numerator(w),'small_loss_identity')
                small_words+=1
            small_classes+=1

# Swapping adjacent blocks: the center commutator and its exact dyadic
# source-bit location. This is a supporting identity, not a new orbit bound.
blocks=[w for ell in range(1,4) for w in product(range(1,4),repeat=ell)]
commutators=0
nonzero_commutators=0
for aa in blocks:
    ca=numerator(aa);da=3**len(aa)-(1<<sum(aa))
    for bb in blocks:
        cb=numerator(bb);db=3**len(bb)-(1<<sum(bb))
        delta=numerator(aa+bb)-numerator(bb+aa)
        check(delta==db*ca-da*cb,'commutator')
        check(Fraction(delta,da*db)==Fraction(ca,da)-Fraction(cb,db),'commutator_center')
        if delta:
            binary_a=''.join('1'+'0'*(a-1) for a in aa)
            binary_b=''.join('1'+'0'*(a-1) for a in bb)
            ab=binary_a+binary_b;ba=binary_b+binary_a
            first=next(i for i,(x,y) in enumerate(zip(ab,ba)) if x!=y)
            check(v2(delta)==first,'commutator_first_bit')
            nonzero_commutators+=1
        else:
            check(aa+bb==bb+aa,'commuting_word')
        commutators+=1

# A fixed formal family with tiny real diameter and all coprime residues.
p=16;t=S[p];q=160
buffer=s-t-3*q-sum(suffix)
baseword=word[:p]+[1,2]*q+[buffer]+suffix
check(buffer==89,'saturation_shape')
check(len(baseword)==n and sum(baseword)==s,'saturation_shape')
basepositions=sums(baseword)
check(all(basepositions[i]<=U[i] for i in range(n+1)),'saturation_guard')
upper_switch_positions=sums(word[:p]+[2,1]*q+[buffer]+suffix)
check(all(upper_switch_positions[i]<=U[i] for i in range(n+1)),'all_switches_guard_envelope')
baseB=numerator(baseword)
increments=[(1<<(t+3*j+1))*3**(n-p-2*j-2) for j in range(q)]
Lambda=Fraction(3**(n-p),1<<(s-t))
width=Fraction(sum(increments),1<<s)
check(width==2*Lambda*(1-Fraction(8,9)**q),'saturation_width_identity')
check(0<width<2*Lambda<Fraction(1,10**19),'saturation_width_bound')
check(2*Lambda<Fraction(5565,10**23),'reported_decimal_width_bound')
low_gap=Fraction(baseB-target,1<<s)
high_gap=low_gap+width
check(high_gap<-141,'not_J71_near')
leading_floor=(3**n*z)//(1<<s)
Y0=leading_floor+1 if leading_floor%2==0 else leading_floor+2
check(Y-Y0==142,'carry_zero_location')
check(old['suffix_and_middle']['carry_interval']==[0,78],'carry_zero_location')
zero_gap=low_gap+(Y-Y0)
check(Fraction(7,10)<zero_gap<zero_gap+width<Fraction(71,100),'carry_zero_location')
fixed_lower16=fixed_certificate['all_prefix_margins'][16]['lower_endpoint_minus_Y']
fixed_lower16=Fraction(int(fixed_lower16['numerator']),int(fixed_lower16['denominator']))
check(fixed_lower16+(Y-Y0)>0,'carry_zero_already_excluded')
free_lower16=endpoint_certificate['all_prefix_margins'][16]['lower_endpoint_minus_Y']
free_lower16=Fraction(int(free_lower16['numerator']),int(free_lower16['denominator']))
check(free_lower16+(Y-Y0)<0,'carry_zero_unfixed_suffix_lower')
free_upper16=endpoint_certificate['all_prefix_margins'][16]['upper_endpoint_minus_Y']
free_upper16=Fraction(int(free_upper16['numerator']),int(free_upper16['denominator']))
check(free_upper16+(Y-Y0)>0,'carry_zero_unfixed_suffix_upper')
check((1<<sum(suffix))*(Y-Y0)%3**len(suffix)!=0,'carry_zero_wrong_suffix')

def subset_witness(modulus, target_residue):
    mask=(1<<modulus)-1
    layers=[1]
    for delta in increments:
        a=delta%modulus
        check(gcd(a,modulus)==1,'modular_unit')
        oldset=layers[-1]
        rotated=((oldset<<a)&mask)|(oldset>>(modulus-a))
        newset=oldset|rotated
        check(newset.bit_count()>=min(modulus,oldset.bit_count()+1),'subset_growth')
        layers.append(newset)
        if newset==mask:break
    check(layers[-1]==mask,'modular_saturation')
    if modulus<=q+1:
        check(len(layers)-1<=modulus-1,'theorem_threshold')
    residue=target_residue%modulus
    choices=[0]*q
    for j in range(len(layers)-2,-1,-1):
        if (layers[j]>>residue)&1:
            continue
        choices[j]=1
        residue=(residue-increments[j])%modulus
        check((layers[j]>>residue)&1,'subset_backtrack')
    check(residue==0,'subset_backtrack')
    return choices,len(layers)-1

moduli=sorted({M for M in range(2,q+2) if gcd(M,6)==1}|{385,5005,85085})
modular_rows=[]
for modulus in moduli:
    choices,steps=subset_witness(modulus,(target-baseB)%modulus)
    values=word[:p]+[a for bit in choices for a in ([2,1] if bit else [1,2])]+[buffer]+suffix
    positions=sums(values)
    B=numerator(values)
    check(B==baseB+sum(c*d for c,d in zip(choices,increments)),'switch_numerator')
    check((B-target)%modulus==0,'target_residue')
    check((B-target)%3**9==0,'fixed_suffix_residue')
    check(len(values)==n and sum(values)==s,'switched_shape')
    check(values[:p]==word[:p] and values[-9:]==suffix,'switched_ends')
    check(all(positions[i]<=U[i] for i in range(n+1)),'switched_guards')
    check((B-target)%(1<<(t+1))==0,'retained_source_bits')
    check(B!=target and (B-target)%(1<<(s+1))!=0,'not_actual_candidate')
    check(baseB<=B<=baseB+sum(increments),'switched_real_interval')
    modular_rows.append({'modulus':modulus,'full_residue_coverage_after_pairs':steps,
                         'target_matching_switch_indices':[i for i,c in enumerate(choices) if c],
                         'source_bits_matched_exactly':v2(B-target),
                         'endpoint_minus_Y':enclosure(Fraction(B-target,1<<s))})

# Generic finite saturation controls for arbitrary unit increment sequences,
# not only the particular geometric sequence used in the worked example.
saturation_sequences=0
for modulus in range(2,10):
    units=[a for a in range(modulus) if gcd(a,modulus)==1]
    # Exhaust all short sequences. Deterministic cyclic rotations supply the
    # full M−1 threshold without an exponential explosion at larger moduli.
    for length in range(1,min(modulus,5)):
        for seq in product(units,repeat=length):
            reached={0}
            for a in seq:
                before=len(reached)
                reached|={(x+a)%modulus for x in reached}
                check(len(reached)>=min(modulus,before+1),'generic_subset_growth')
            check(len(reached)>=min(modulus,length+1),'generic_subset_size')
            saturation_sequences+=1
    for shift in range(len(units)):
        seq=[units[(j+shift)%len(units)] for j in range(modulus-1)]
        reached={0}
        for a in seq:reached|={(x+a)%modulus for x in reached}
        check(len(reached)==modulus,'generic_threshold')

# Actual periodic shadows are retained as a control on source-height scope.
# These checks claim only the specified prefix, not termination of the family.
shadow_checks=0
for k in range(1,41):
    x0=(1<<(3*k+1))-5
    xx=x0
    for j in range(k):
        for a in [1,2]:
            check(v2(3*xx+1)==a,'actual_shadow')
            xx=(3*xx+1)>>a
            check(xx>=x0,'actual_shadow')
            shadow_checks+=1
    check(v2(3*xx+1)==3,'actual_shadow_exit')
    check(v2(x0+5)==3*k+1,'shadow_source_height')

certificates={
    'status':'passed',
    'scope':'Exact necessary upper bounds exclude the stated carry/suffix after prefix19 and the same carry with every suffix after prefix32. No uniform residual exclusion or all-carry exclusion is claimed.',
    'r':r,'L':L,'N':str(N),'normalized_source':str(z),
    'n':n,'s':s,'candidate_carry':71,'candidate_endpoint':str(Y),
    'fixed_suffix':fixed_certificate,
    'endpoint_only':endpoint_certificate,
}
certificate_path=out/'r4_j71_short_certificates.json'
certificate_path.write_text(json.dumps(certificates,indent=2)+'\n')
receipt={
    'status':'passed',
    'scope':'Finite exact controls of short carry certificates, extremal loss/center identities, block commutators, and fixed-modulus saturation in a narrow but non-J71-near formal interval. No uniform Collatz or infinite-orbit conclusion.',
    'driver_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
    'input_path':str(input_path.relative_to(repo)),
    'input_sha256':sha256(input_path.read_bytes()).hexdigest(),
    'certificate_path':certificate_path.name,
    'certificate_sha256':sha256(certificate_path.read_bytes()).hexdigest(),
    'actual_forward_replay_odd_steps':32,
    'canonical_shortcut_prefix_steps':T0,
    'fixed_suffix_backward_control_steps':9,
    'first_fixed_suffix_exclusion_prefix':19,
    'first_endpoint_only_exclusion_prefix':32,
    'small_extremal_classes':small_classes,
    'small_extremal_word_comparisons':small_words,
    'block_commutator_pairs':commutators,
    'nonzero_block_commutators':nonzero_commutators,
    'generic_saturation_sequences':saturation_sequences,
    'modular_family':{
        'prefix_length':p,'prefix_total':t,'switchable_pairs':q,
        'buffer_valuation':buffer,'suffix':suffix,
        'total_odd_steps':n,'total_divisions':s,
        'preserved_source_bits':t+1,
        'preserved_suffix_ternary_conductor':3**len(suffix),
        'real_width':fraction_data(width),
        'strict_width_upper_bound':fraction_data(2*Lambda),
        'strict_width_upper_enclosure':enclosure(2*Lambda,24),
        'endpoint_minus_Y_low':enclosure(low_gap),
        'endpoint_minus_Y_high':enclosure(high_gap),
        'original_zero_carry_endpoint':str(Y0),
        'endpoint_minus_zero_carry_low':enclosure(zero_gap),
        'endpoint_minus_zero_carry_high':enclosure(zero_gap+width),
        'zero_carry_is_in_original_window':True,
        'zero_carry_already_below_sharp_prefix16_fixed_suffix_interval':True,
        'zero_carry_retained_by_prefix16_interval_without_fixed_suffix':True,
        'prefix16_unfixed_suffix_lower_minus_zero_carry':enclosure(free_lower16+(Y-Y0)),
        'zero_carry_does_not_satisfy_fixed_J71_suffix_congruence':True,
        'all_moduli_coprime_to6_through':q+1,
        'additional_verified_moduli':[385,5005,85085],
        'modular_witnesses':modular_rows,
        'not_near_the_J71_candidate':True,
        'does_not_prove_saturation_inside_a_specified_carry_cell':True,
    },
    'actual_shadow_control_k_range':[1,40],
    'actual_shadow_transitions':shadow_checks,
    'entire_shadow_family_termination_claimed':False,
    'counts':dict(sorted(counts.items())),
    'total_checks':sum(counts.values()),
}
(out/'separated_blocks_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:receipt[k] for k in ['status','total_checks','first_fixed_suffix_exclusion_prefix','first_endpoint_only_exclusion_prefix','small_extremal_classes','block_commutator_pairs','generic_saturation_sequences']},indent=2))
print(json.dumps({'modular_width_upper':float(2*Lambda),'modular_low_gap':float(low_gap),
                  'largest_modulus':modular_rows[-1]['modulus'],
                  'largest_modulus_full_after_pairs':modular_rows[-1]['full_residue_coverage_after_pairs']},indent=2))
