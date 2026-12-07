#!/usr/bin/env python3
"""Exact finite controls for real mean and polynomial-moment identities.

The uniform and asymptotic conclusions rest on the written proof. These
checks compare word enumeration, binomial probabilities, and a triangular
moment recurrence, and certify the explicit finite resonance inequality.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
import hashlib
import json


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(1, total-length+2):
        for rest in compositions(total-first, length-1):
            yield (first,) + rest


def direct_offset(word):
    value = Fraction(0)
    for valuation in word:
        value = (3*value+1)/2**valuation
    return value


def upper_tail(trials, threshold, success):
    return sum((Fraction(comb(trials,j))*success**j*(1-success)**(trials-j)
                for j in range(threshold,trials+1)),Fraction(0))


def exact_mean(length,total):
    count=comb(total-1,length-1)
    difference=upper_tail(total,length,Fraction(3,4))-upper_tail(total,length,Fraction(1,2))
    return Fraction(2**(total-1),count)*difference+(Fraction(3**length,2**total)-1)/2


def run():
    max_total,max_length,max_power=16,8,3
    moments={(0,0,0):Fraction(1)}
    recurrence_checks=0
    for length in range(1,max_length+1):
        for total in range(length,max_total+1):
            for power in range(max_power+1):
                result=Fraction(0)
                for last in range(1,total-length+2):
                    result+=sum((comb(power,j)*3**j*moments.get((length-1,total-last,j),Fraction(0))
                                 for j in range(power+1)),Fraction(0))/2**(power*last)
                moments[length,total,power]=result
    words=parameter_cases=0
    for total in range(1,max_total+1):
        for length in range(1,min(total,max_length)+1):
            count=0
            sums=[Fraction(0) for _ in range(max_power+1)]
            for word in compositions(total,length):
                count+=1;words+=1
                value=direct_offset(word)
                for power in range(max_power+1):sums[power]+=value**power
            assert count==comb(total-1,length-1)
            assert sums[1]/count==exact_mean(length,total)
            for power in range(max_power+1):
                assert sums[power]==moments[length,total,power]
                recurrence_checks+=1
            parameter_cases+=1
    critical_cases=0
    for length in range(1,65):
        value=exact_mean(length,2*length)
        central=comb(2*length,length)
        epsilon=1-upper_tail(2*length,length,Fraction(3,4))
        specialized=Fraction(4**length,2*central)-1+Fraction(1,2)*Fraction(3,4)**length-Fraction(4**length,central)*epsilon
        assert value==specialized
        assert value>0 and value**2<length
        assert central**2*4*length>=16**length
        assert epsilon<=Fraction(3,4)**length
        critical_cases+=1
    assert 112*10000*64**60<81**60
    proof=Path(__file__).with_name('EXACT_REAL_MEAN.md')
    return {
        'status':'passed',
        'scope':'Finite exact controls, not an asymptotic or specified-source descent proof.',
        'ranges':{'max_total':max_total,'max_length':max_length,'polynomial_moments_through_degree':max_power,'critical_lengths':{'min':1,'max':64}},
        'checks':{'compositions_enumerated':words,'exact_mean_parameter_cases':parameter_cases,'polynomial_moment_identities':recurrence_checks,'critical_specializations_and_bounds':critical_cases},
        'finite_resonance':{'source':1,'length':240,'total':480,'source_precision':121,'free_length':180,'adjusted_total':360,'primitive_frequency':'2^360 modulo 3^240','magnitude_strict_lower_bound':'9999/10000','exact_inequality':'112*10000*64^60 < 81^60'},
        'proof_sha256':hashlib.sha256(proof.read_bytes()).hexdigest(),
        'limitations':['The Gaussian-window and phase-diagram conclusions use written proofs.','The check does not establish a new Collatz verification interval.','The 240-letter resonance is a Fourier obstruction, not a Collatz counterexample.']}


if __name__=='__main__':
    receipt=run()
    Path(__file__).with_name('real_mean_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))
