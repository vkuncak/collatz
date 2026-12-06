#!/usr/bin/env python3
"""Exact small-word coalescence filters for n=2^L-c, c in {1,5,17}.

A certificate gives a positive m<n whose forward inverse_word reaches
the same checkpoint as forward_word from n. The certificate rejects a
least-counterexample candidate; it does not by itself prove convergence.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import time


def words(max_length: int):
    # Every tested forward prefix has multiplier >=1. A smaller source
    # therefore requires a strictly expanding source word. Leading zeroes
    # can be removed, producing an even smaller source for the same target.
    powers=[3**t for t in range(max_length+1)]
    stack=[("1",1,1)]
    while stack:
        word,t,b=stack.pop()
        h=len(word)
        if powers[t]>(1<<h):yield (word,h,t,b)
        if h<max_length:
            stack.append((word+"0",t,b))
            stack.append((word+"1",t+1,3*b+(1<<h)))


def log2_mod_power3(rhs: int, exponent: int) -> int:
    assert exponent>=1 and rhs%3
    residue=0 if rhs%3==1 else 1
    period=2
    modulus=3
    for _ in range(1,exponent):
        modulus*=3
        residue=next(residue+t*period for t in range(3)
                     if pow(2,residue+t*period,modulus)==rhs%modulus)
        period*=3
    return residue


def derive(c: int, fword: str, j: int, s: int, z: int,
           qword: str, h: int, t: int, b: int, max_power: int):
    # y=3^s*2^(L-j)+z; m=(2^h*y-b)/3^t.
    a=3**t
    B=(1<<h)*3**s
    gain=(a<<j)-B
    if gain<=0:return None
    E=(z<<h)-b
    divisor=3**min(s,t)
    if E%divisor:return None
    if t<=s:
        residue,period,power=0,1,0
    else:
        power=t-s
        if power>max_power:return None
        rhs=(-E//divisor)%(3**power)
        if rhs%3==0:return None
        period=2*3**(power-1)
        residue=(log2_mod_power3(rhs,power)-h+j)%period
    threshold=max(0,(-E)//B,(E+a*c)//gain)
    minimum_L=max(j+threshold.bit_length(),j,(c+2).bit_length())
    return {"defect":c,"exponent_residue":residue,"exponent_modulus":period,
            "minimum_exponent":minimum_L,"forward_word":fword,"source_word":qword,
            "forward_steps":j,"forward_odds":s,"negative_checkpoint":z,
            "source_steps":h,"source_odds":t,"source_offset":b,
            "residual_power_of_three":power}


def normalize(records: list[dict]) -> list[dict]:
    best={}
    for r in records:
        key=(r["exponent_modulus"],r["exponent_residue"])
        score=(r["minimum_exponent"],r["forward_steps"]+r["source_steps"],
               r["forward_steps"],r["source_word"])
        if key not in best or score<best[key][0]:best[key]=(score,r)
    kept=[]
    for _,r in sorted(best.values(),key=lambda x:(x[1]["exponent_modulus"],x[1]["exponent_residue"])):
        if any(r["exponent_residue"]%p["exponent_modulus"]==p["exponent_residue"]
               and r["exponent_modulus"]%p["exponent_modulus"]==0
               and r["minimum_exponent"]>=p["minimum_exponent"] for p in kept):continue
        kept.append(r)
    return kept


def admissible_residues(records: list[dict], modulus: int) -> list[int]:
    return [r for r in range(modulus) if r%2 and not any(
        r%p["exponent_modulus"]==p["exponent_residue"]
        for p in records if modulus%p["exponent_modulus"]==0)]


def reduced_period(survivors: list[int], period: int):
    alive=set(survivors)
    choices=[1]
    p=2
    while p<=period:
        choices.append(p)
        p*=3
    for p in choices:
        if period%p==0 and all((r in alive)==((r%p) in alive) for r in range(period)):
            return p,sorted({r%p for r in alive})
    raise AssertionError("Original period must work")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--source-depth",type=int,default=22)
    parser.add_argument("--forward-depth",type=int,default=44)
    parser.add_argument("--max-power-three",type=int,default=8)
    args=parser.parse_args()
    started=time.monotonic()
    qwords=list(words(args.source_depth))
    output={"scope":"Necessary conditions for least counterexamples, obtained from finite coalescence certificates; surviving classes do not establish divergence.",
            "source_depth":args.source_depth,"forward_depth":args.forward_depth,
            "max_residual_power_three":args.max_power_three,
            "period":2*3**(args.max_power_three-1),"families":{}}
    for c in (1,5,17):
        raw=[]
        j=s=0;z=-c;fword=""
        for j in range(args.forward_depth+1):
            assert 3**s >= (1<<j)
            for qword,h,t,b in qwords:
                r=derive(c,fword,j,s,z,qword,h,t,b,args.max_power_three)
                if r is not None:raw.append(r)
            if z&1:
                fword+="1";z=(3*z+1)//2;s+=1
            else:
                fword+="0";z//=2
        normalized=normalize(raw)
        direct=normalize([r for r in raw if r["forward_steps"]==0])
        common_threshold=max([7]+[r["minimum_exponent"] for r in normalized])
        period=output["period"]
        survivors=admissible_residues(normalized,period)
        effective_period,effective_survivors=reduced_period(survivors,period)
        layers={}
        for power in range(1,args.max_power_three+1):
            modulus=2*3**(power-1)
            # Projection of the complete surviving set also incorporates
            # a coarser class covered jointly by finer congruences.
            survive=sorted({r%modulus for r in survivors})
            layers[str(modulus)]={"survivor_count":len(survive),"residues":survive}
        next_L=[]
        for start in (1_000_001,10_000_001,100_000_001):
            candidate=start
            while candidate%period not in survivors:candidate+=1
            next_L.append({"at_least":start,"first_surviving_exponent":candidate})
        family={"all_even_exponents_excluded":True,
                "even_exclusion":"Hercher initial-even-run merger" if c==1 else "direct odd preimage (2*n-1)/3",
                "common_threshold":common_threshold,"raw_witnesses":len(raw),
                "normalized_witnesses":len(normalized),"direct_witnesses":direct,
                "coalescence_witnesses":normalized,"small_periods":layers,
                "minimal_period":effective_period,
                "survivors_in_minimal_period":effective_survivors,
                "survivors_in_full_period":survivors,"suggested_exponents":next_L}
        output["families"][str(c)]=family
        print(json.dumps({"defect":c,"raw":len(raw),"normalized":len(normalized),
                          "survivors":len(survivors),"period":period,
                          "threshold":common_threshold,"suggested_exponents":next_L}),flush=True)
    output["elapsed_seconds"]=round(time.monotonic()-started,3)
    target=Path(__file__).with_name("coalescence_filters.json")
    target.write_text(json.dumps(output,indent=2)+"\n")
    print(json.dumps({"elapsed_seconds":output["elapsed_seconds"]}),flush=True)


if __name__=="__main__":main()
