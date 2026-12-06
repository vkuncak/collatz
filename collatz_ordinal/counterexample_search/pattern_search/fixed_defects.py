#!/usr/bin/env python3
"""Classify fixed-defect strings 2^L-c by their stable negative center.

A contracting finite prefix proves uniform first descent for large L.
A repeated negative state before any contraction proves that this particular
uniform-prefix method can never succeed: the center's expanding cycle
repeats forever. It is not evidence of divergence for any positive lift.
"""
from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import time

from search_patterns import evaluate


def classify(c: int, limit: int) -> dict:
    z=-c
    a,b,d=1,0,1
    word=[]
    seen={z:(0,0)}
    path=[z]
    odd_count=0
    for k in range(1,limit+1):
        bit=z&1
        word.append(str(bit))
        if bit:
            z=(3*z+1)//2
            a,b=3*a,3*b+d
            odd_count+=1
        else:z//=2
        d*=2
        assert d*z==-a*c+b
        if a<d:
            cutoff=max(2,b//(d-a)+1)
            l0=max(k,c.bit_length())
            while (1<<l0)-c<cutoff:l0+=1
            return {"defect":c,"status":"uniform_first_descent",
                    "parity_word":"".join(word),"steps":k,"odd_steps":odd_count,
                    "offset_hex":hex(b),"cutoff_hex":hex(cutoff),"exponent_from":l0}
        if z in seen:
            start,source_odds=seen[z]
            cycle=path[start:]
            assert 3**(odd_count-source_odds)>(1<<(k-start))
            smallest=min(range(len(cycle)),key=lambda i:abs(cycle[i]))
            canonical=cycle[smallest:]+cycle[:smallest]
            return {"defect":c,"status":"negative_cycle_blocks_uniform_prefix",
                    "parity_word":"".join(word),"preperiod_steps":start,
                    "period_steps":k-start,"period_odd_steps":odd_count-source_odds,
                    "cycle":canonical}
        seen[z]=(k,odd_count)
        path.append(z)
    return {"defect":c,"status":"classification_step_limit","steps":limit,
            "negative_endpoint_hex":hex(z)}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--max-defect",type=int,default=65535)
    parser.add_argument("--step-limit",type=int,default=20000)
    args=parser.parse_args()
    started=time.monotonic()
    records=[]
    finite_count=0
    finite_failures=[]
    for c in range(1,args.max_defect+1,2):
        r=classify(c,args.step_limit)
        if r["status"]=="uniform_first_descent":
            finite=[]
            for l in range(max(1,c.bit_length()),r["exponent_from"]):
                n=(1<<l)-c
                if n==1:
                    finite.append({"exponent":l,"status":"terminal_one"})
                    continue
                e=evaluate(n,limit=100000,stop_at_first_descent=True,basin=1)
                finite.append({"exponent":l,"first_descent_steps":e["first_descent_steps"]})
                finite_count+=1
                if e["first_descent_steps"] is None:finite_failures.append({"defect":c,"exponent":l,"evaluation":e})
            r["shorter_exponents"]=finite
        records.append(r)
    payload=json.dumps(records,separators=(",",":"),sort_keys=True).encode()
    directory=Path(__file__).resolve().parent
    with gzip.GzipFile(filename=str(directory/"fixed_defect_certificates.json.gz"),mode="wb",mtime=0) as f:f.write(payload)
    residuals=[r for r in records if r["status"]!="uniform_first_descent"]
    cycle_counts=Counter(tuple(r["cycle"]) for r in residuals if "cycle" in r)
    summary={"scope":"Uniform first-descent exclusion or exact obstruction to this particular prefix method; negative cycles are not positive counterexamples.",
             "maximum_defect":args.max_defect,"distinct_odd_defects":len(records),
             "statuses":dict(Counter(r["status"] for r in records)),
             "negative_cycle_counts":[{"cycle":list(c),"defects":count} for c,count in cycle_counts.items()],
             "finite_exceptions_checked":finite_count,"finite_failures":finite_failures,
             "first_residual_defects":[r["defect"] for r in residuals[:100]],
             "largest_contraction_prefix":max(r["steps"] for r in records if r["status"]=="uniform_first_descent"),
             "largest_exponent_threshold":max(r["exponent_from"] for r in records if r["status"]=="uniform_first_descent"),
             "uncompressed_certificate_sha256":hashlib.sha256(payload).hexdigest(),
             "elapsed_seconds":round(time.monotonic()-started,3)}
    (directory/"fixed_defects_summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary),flush=True)


if __name__=="__main__":main()
