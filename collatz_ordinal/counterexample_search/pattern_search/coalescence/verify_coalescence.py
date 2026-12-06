#!/usr/bin/env python3
"""Independent exact checks of the saved small-word merger certificates."""
from __future__ import annotations

import json
from pathlib import Path
import time


def C(n):return (3*n+1)//2 if n%2 else n//2


def coefficients(word):
    # Independent reverse-sum form of the chronological affine offset.
    s=0;b=0
    for j in range(len(word)-1,-1,-1):
        if word[j]=="1":
            b+=(1<<j)*3**s
            s+=1
    return 3**s,b,1<<len(word),s


def replay(n,word,positive):
    x=n
    for bit in word:
        if positive:assert x>1
        assert x%2==int(bit)
        x=C(x)
    return x


def main():
    start=time.monotonic()
    folder=Path(__file__).resolve().parent
    data=json.loads((folder/"coalescence_filters.json").read_text())
    count=sample_count=0
    report={"scope":"Certificate validity and classification from the stored clauses; not an independent replay of source-word enumeration.","families":{}}
    for cs,f in data["families"].items():
        c=int(cs)
        for r in f["coalescence_witnesses"]:
            p,q=r["forward_word"],r["source_word"]
            Ap,bp,Dp,s=coefficients(p)
            Aq,bq,Dq,t=coefficients(q)
            j,h=len(p),len(q)
            assert (j,s,h,t,bq)==(r["forward_steps"],r["forward_odds"],r["source_steps"],r["source_odds"],r["source_offset"])
            z=replay(-c,p,False)
            assert z==r["negative_checkpoint"]
            assert Dp*z==-Ap*c+bp
            assert Ap>=Dp
            B=Dq*Ap
            E=Dq*z-bq
            gain=Aq*Dp-B
            assert gain>0
            Lmin=r["minimum_exponent"]
            assert Lmin>=j and (1<<Lmin)-c>2
            Y=1<<(Lmin-j)
            assert B*Y+E>0
            assert gain*Y-E-Aq*c>0
            modulus,residue=r["exponent_modulus"],r["exponent_residue"]
            if t<=s:
                assert modulus==1 and residue==0 and E%Aq==0
            else:
                power=t-s
                assert E%(3**s)==0
                M=3**power
                assert modulus==2*3**(power-1)
                assert pow(2,modulus,M)==1
                assert pow(2,modulus//2,M)!=1
                if power>1:assert pow(2,modulus//3,M)!=1
                assert (pow(2,(residue+h-j)%modulus,M)+E//(3**s))%M==0
            first_L=max(7,Lmin)
            first_L+=(residue-first_L)%modulus
            for L in (first_L,first_L+modulus):
                n=(1<<L)-c
                y=replay(n,p,True)
                numerator=Dq*y-bq
                assert numerator%Aq==0
                m=numerator//Aq
                assert 1<m<n and y>2
                assert replay(m,q,True)==y
                sample_count+=1
            count+=1
        period=data["period"]
        blocked=set(range(0,period,2))
        for r in f["coalescence_witnesses"]:
            mod=r["exponent_modulus"]
            assert period%mod==0
            blocked.update(range(r["exponent_residue"],period,mod))
        surviving=sorted(set(range(period))-blocked)
        assert surviving==f["survivors_in_full_period"]
        reduced=f["minimal_period"]
        reduced_alive=set(f["survivors_in_minimal_period"])
        assert period%reduced==0
        assert surviving==[r for r in range(period) if r%reduced in reduced_alive]
        for smaller in (1,2,6,18,54,162,486):
            if smaller<reduced and reduced%smaller==0:
                assert any((r in reduced_alive)!=((r%smaller) in reduced_alive) for r in range(reduced))
        for mod,layer in f["small_periods"].items():
            projected=sorted({a%int(mod) for a in surviving})
            assert projected==layer["residues"]
            assert len(projected)==layer["survivor_count"]
        for row in f["suggested_exponents"]:
            L=row["first_surviving_exponent"]
            assert L>=row["at_least"] and L%period in surviving
            assert all(k%period not in surviving for k in range(row["at_least"],L))
        report["families"][cs]={"clauses_checked":len(f["coalescence_witnesses"]),
                                 "surviving_classes":len(reduced_alive),"period":reduced,
                                 "minimum_exponent":f["common_threshold"]}

    # Controls for the independently justified even-exponent exclusions.
    for c in (1,5,17):
        for L in range(8,100,2):
            n=(1<<L)-c
            if c==1:
                m=(n-1)//2
                x,y=n,m
                for _ in range(L+2):x=C(x)
                for _ in range(L+1):y=C(y)
                assert x==y>2 and 1<m<n
            else:
                assert (2*n-1)%3==0
                m=(2*n-1)//3
                assert 1<m<n and m%2 and C(m)==n
    report.update({"clauses_checked":count,"positive_primitive_merger_replays":sample_count,
                   "even_exponent_controls":138,"elapsed_seconds":round(time.monotonic()-start,3)})
    (folder/"verification.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report),flush=True)


if __name__=="__main__":main()
