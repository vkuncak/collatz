#!/usr/bin/env python3
"""Exact finite audits of partial dyadic source conditioning.

The infinite Fourier/moment conclusions are proved in the companion note;
this checker audits the arithmetic fibers, censored normalization, rational
restart, boundary cases, and one fully explicit finite conductor obstruction.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import comb
from pathlib import Path
import json


def compositions(s,n):
    if n==1:
        if s>=1:
            yield (s,)
        return
    for a in range(1,s-n+2):
        for tail in compositions(s-a,n-1):
            yield (a,)+tail


def v2(x):
    assert x>0
    return (x & -x).bit_length()-1


def affine(a,x):
    x=Fraction(x)
    for part in a:
        x=(3*x+1)/(2**part)
    return x


def numerator(a):
    total=0
    b=0
    for part in a:
        b=3*b+2**total
        total+=part
    return b


@lru_cache(None)
def source_cut(z,h):
    values=[]
    total=0
    b=0
    x=z
    while True:
        part=v2(3*x+1)
        if total+part>=h:
            break
        b=3*b+2**total
        values.append(part)
        total+=part
        x=(3*x+1)//2**part
    return tuple(values),total,b,x,h-total


def full_word(z,n):
    out=[]
    for _ in range(n):
        a=v2(3*z+1)
        out.append(a)
        z=(3*z+1)//2**a
    return tuple(out)


def v3_fraction(x):
    if x==0:
        return None
    num=abs(x.numerator)
    den=x.denominator
    out=0
    while num%3==0:
        num//=3
        out+=1
    while den%3==0:
        den//=3
        out-=1
    return out


def mod_fraction(x,mod):
    return x.numerator*pow(x.denominator,-1,mod)%mod


def main():
    count={'original_compositions':0,'partial_word_checks':0,
           'nonempty_fibers':0,'source_residues_including_empty':0,
           'full_source_singletons':0,'censor_odd_checks':0,'censor_even_checks':0}
    for s in range(1,14):
        for n in range(1,min(6,s)+1):
            words=list(compositions(s,n))
            assert len(words)==comb(s-1,n-1)
            count['original_compositions']+=len(words)
            modulus=2**(s+1)
            full={}
            for a in words:
                bn=numerator(a)
                assert affine(a,0)==Fraction(bn,2**s)
                residue=(2**s-bn)*pow(3**n,-1,modulus)%modulus
                assert residue%2==1 and residue not in full
                full[residue]=a
                assert full_word(residue,n)==a
                count['full_source_singletons']+=1
            for h in range(1,s+1):
                groups=defaultdict(list)
                for residue,a in full.items():
                    groups[residue%(2**h)].append(a)
                for z,aa in groups.items():
                    prefix,t,bp,zp,c=source_cut(z,h)
                    p=len(prefix)
                    m=n-p
                    u=s-h+1
                    assert m>=1 and u>=m
                    assert len(aa)==comb(s-h,m-1)
                    mapped=set()
                    delta=Fraction(3**(m-1)*(3*bp+2**t-2**(h-1)),2**s)
                    restart=Fraction(Fraction(3*zp+1,2**(c-1))-1,3)
                    assert restart>0 and restart.numerator%2==1
                    assert (restart.denominator==1)==(c%2==1)
                    for a in aa:
                        assert a[:p]==prefix and a[p]>=c
                        b=(a[p]-c+1,)+a[p+1:]
                        assert len(b)==m and min(b)>=1 and sum(b)==u
                        assert b not in mapped
                        mapped.add(b)
                        assert affine(a,0)==affine(b,0)+delta
                        assert affine(a,z)==affine(b,restart)
                        if c%2:
                            assert v3_fraction(delta) is None or v3_fraction(delta)>=m
                            count['censor_odd_checks']+=1
                        else:
                            assert v3_fraction(delta)==m-1
                            count['censor_even_checks']+=1
                        if m>=2:
                            assert mod_fraction(affine(a,0),3**(m-1))==mod_fraction(affine(b,0),3**(m-1))
                        count['partial_word_checks']+=1
                    assert len(mapped)==comb(u-1,m-1)
                    count['nonempty_fibers']+=1
                if h<=8:
                    for z in range(1,2**h,2):
                        prefix,t,bp,zp,c=source_cut(z,h)
                        m=n-len(prefix)
                        u=s-h+1
                        expected=0 if m<=0 or u<m else comb(s-h,m-1)
                        assert len(groups.get(z,()))==expected
                        count['source_residues_including_empty']+=1
    censor_examples=[]
    for n in range(1,20,2):
        s=2*n
        h=n+1
        z=(2**(n+1)-1)//3
        assert 3*z+1==2**h
        prefix,t,bp,zp,c=source_cut(z,h)
        assert prefix==() and c==h
        assert s-h+1==n
        a=(n+1,)+(1,)*(n-1)
        assert sum(a)==s
        assert (3**n*z+numerator(a))%(2**h)==0
        censor_examples.append({'n':n,'s':s,'h':h,'source':str(z),'adjusted_mean':1})
    q=100
    m=3*q
    # Equation (23), using pi<4 and sqrt(m)<=m, gives this rational error.
    error=Fraction(32,3)*m*m*Fraction(64,81)**q
    assert error<Fraction(1,10000)
    barrier={'q':q,'source':1,'n':4*q,'s':8*q,'h':2*q+1,
             'free_length':m,'adjusted_total':2*m,
             'original_mean':2,'adjusted_mean':2,
             'primitive_frequency':'2^600 mod 3^400',
             'coefficient_strict_lower_bound':'9999/10000',
             'verified_exact_inequality':'(32/3)*300^2*(64/81)^100 < 1/10000'}
    result={'status':'passed','scope':'Finite exact arithmetic audit; the analytic theorems are proved in the note.',
            'counts':count,'censor_singleton_examples':censor_examples,
            'finite_full_conductor_obstruction':barrier}
    out=Path(__file__).with_name('partial_conditioning_receipt.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
