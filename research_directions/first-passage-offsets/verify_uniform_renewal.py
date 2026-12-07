#!/usr/bin/env python3
"""Exact finite audits of identities in the tilted-renewal proof.

This does not verify an asymptotic Fourier-decay theorem. It compares two
independent descriptions of the marked renewal potential, and checks pairing
and reversal for a complete finite range of positive compositions.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
import json


def compositions(total, length):
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total-length+2):
        for rest in compositions(total-first,length-1):
            yield (first,)+rest


def audit_renewal(mu, jmax=7, lmax=36):
    q=1-1/mu
    bm={b:Fraction(b-1)*mu**-2*q**(b-2) for b in range(2,lmax+1)}
    p=bm[3]
    # A: exact first-mark holding distribution, using only unmarked increments.
    unmarked=[[Fraction(0) for _ in range(lmax+1)] for _ in range(jmax)]
    unmarked[0][0]=Fraction(1)
    for j in range(1,jmax):
        for ell in range(lmax+1):
            unmarked[j][ell]=sum((unmarked[j-1][ell-b]*prob for b,prob in bm.items()
                                   if b != 3 and b <= ell),Fraction(0))
    hold={(j,ell):p*unmarked[j-1][ell-3]
          for j in range(1,jmax+1) for ell in range(3,lmax+1)}
    # B: renewal equation, summing arbitrary numbers of holding increments.
    potential=[[Fraction(0) for _ in range(lmax+1)] for _ in range(jmax+1)]
    potential[0][0]=Fraction(1)
    for j in range(1,jmax+1):
        for ell in range(lmax+1):
            potential[j][ell]=sum((potential[j-a][ell-b]*prob
                                    for (a,b),prob in hold.items()
                                    if a <= j and b <= ell and prob),Fraction(0))
    checks=0
    # C: independent closed negative-binomial mass formula.
    for j in range(1,jmax+1):
        for ell in range(lmax+1):
            k=2*(j-1)
            t=ell-3
            if k == 0:
                rhs=p if t == 0 else Fraction(0)
            elif t >= k:
                rhs=p*comb(t-1,k-1)*mu**-k*q**(t-k)
            else:
                rhs=Fraction(0)
            assert potential[j][ell] == rhs, (mu,j,ell,potential[j][ell],rhs)
            checks+=1
    # First-passage distribution via both paths of the original pair walk
    # and convolution of the potential with the holding distribution.
    first_checks=0
    for height in (0,3,7,12):
        # Direct recursion between successive marked states; stop on crossing.
        alive={(0,0):Fraction(1)}
        exit_mass={}
        for j in range(jmax+1):
            for ell in range(min(height,lmax)+1):
                mass=alive.get((j,ell),Fraction(0))
                if not mass:
                    continue
                for (dj,dl),prob in hold.items():
                    jp,lp=j+dj,ell+dl
                    if jp>jmax or lp>lmax or not prob:
                        continue
                    target=exit_mass if lp>height else alive
                    target[jp,lp]=target.get((jp,lp),Fraction(0))+mass*prob
        for j in range(1,jmax+1):
            for ell in range(height+1,lmax+1):
                convolution=sum((potential[a][b]*hold.get((j-a,ell-b),Fraction(0))
                                  for a in range(j) for b in range(height+1)),Fraction(0))
                assert exit_mass.get((j,ell),Fraction(0))==convolution
                first_checks+=1
    return {'mean':str(mu),'mark_probability':str(p),
            'renewal_potential_equalities':checks,'first_passage_equalities':first_checks}


def audit_compositions():
    checks=0
    for n in range(1,7):
        for s in range(n,13):
            words=list(compositions(s,n))
            assert len(words)==comb(s-1,n-1)
            for a in words:
                # F(a), G(reverse(a)), and paired G(a) are independently built.
                f=sum((Fraction(3**(n-j-1),2**sum(a[j:])) for j in range(n)),Fraction(0))
                rev=a[::-1]
                g_rev=sum((Fraction(3**j,2**sum(rev[:j+1])) for j in range(n)),Fraction(0))
                assert f==g_rev
                g=sum((Fraction(3**j,2**sum(a[:j+1])) for j in range(n)),Fraction(0))
                paired=Fraction(0)
                total=0
                for j in range(n//2):
                    total+=a[2*j]+a[2*j+1]
                    paired+=Fraction(3**(2*j)*(2**a[2*j+1]+3),2**total)
                if n%2:
                    paired+=Fraction(3**(n-1),2**s)
                assert paired==g
                for mu in (Fraction(8,5),Fraction(32,17),Fraction(2),Fraction(3)):
                    q=1-1/mu
                    weight=Fraction(1)
                    for v in a:
                        weight*=mu**-1*q**(v-1)
                    assert weight==mu**-n*q**(s-n)
                checks+=1
    return {'positive_compositions_checked':checks,
            'independent_identities_per_composition':6}


def main():
    out={'status':'passed',
         'scope':'Exact finite identity audit only; not a proof of asymptotic decay.',
         'renewal':[audit_renewal(mu) for mu in (Fraction(8,5),Fraction(32,17),Fraction(2),Fraction(3))],
         'compositions':audit_compositions()}
    path=Path(__file__).with_name('uniform_renewal_receipt.json')
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))

if __name__=='__main__':
    main()
