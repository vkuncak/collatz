#!/usr/bin/env python3
"""Independent elementary-step verification of the saved search artifacts.

No search evaluator or odd-step accelerator is imported. Infinite motif
claims are checked using exact affine arithmetic plus a stable-residue
argument, and every finite exceptional input is replayed one step at a time.
"""
from __future__ import annotations

import gzip
import hashlib
import json
from pathlib import Path
import time


HERE = Path(__file__).resolve().parent


def step(x: int) -> int:
    return (3*x+1)//2 if x % 2 else x//2


def first_descent(n: int, limit: int) -> tuple[int, int]:
    x = n
    for k in range(1, limit+1):
        x = step(x)
        if x < n:
            return k, x
    raise AssertionError(("No first descent within verification cap", n.bit_length(), limit))


def repeat_value(motif: int, width: int, repeats: int) -> int:
    n = 0
    for _ in range(repeats):
        n = (n << width) + motif
    return n


def rebuild(spec: dict) -> int:
    if spec["kind"] == "periodic_binary":
        return repeat_value(int(spec["motif_hex"], 16), spec["width"], spec["repeats"])
    word = spec["parity_word"]
    odds_after = 0
    b = 0
    for j in range(len(word)-1, -1, -1):
        if word[j] == "1":
            b += (1 << j) * 3**odds_after
            odds_after += 1
    delta = 3**odds_after - (1 << len(word))
    modulus = 1 << spec["precision_bits"]
    n = (-b * pow(delta, -1, modulus)) % modulus + spec["lift"] * modulus
    assert (delta*n+b) % modulus == 0
    return n


def digest(n: int) -> str:
    return hashlib.sha256(n.to_bytes((n.bit_length()+7)//8,"big")).hexdigest()


def verify_fixed_defects() -> dict:
    summary=json.loads((HERE/"fixed_defects_summary.json").read_text())
    raw=gzip.decompress((HERE/"fixed_defect_certificates.json.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest()==summary["uncompressed_certificate_sha256"]
    records=json.loads(raw)
    assert {r["defect"] for r in records}==set(range(1,summary["maximum_defect"]+1,2))
    assert len(records)==summary["distinct_odd_defects"]
    uniform=blocked=finite=0
    for r in records:
        c=r["defect"]
        word=r["parity_word"]
        if r["status"]=="uniform_first_descent":
            uniform+=1
            l0=r["exponent_from"]
            n0=(1<<l0)-c
            x=n0
            for bit in word:
                assert x%2==int(bit)
                x=step(x)
            k,s=len(word),word.count("1")
            assert k==r["steps"] and s==r["odd_steps"]
            assert 3**s<(1<<k) and x<n0
            b=(1<<k)*x-3**s*n0
            assert b==int(r["offset_hex"],16) and b>=0
            cutoff=max(2,b//((1<<k)-3**s)+1)
            assert cutoff==int(r["cutoff_hex"],16) and n0>=cutoff and l0>=k
            assert (n0+c)%(1<<k)==0
            assert len(r["shorter_exponents"])==l0-max(1,c.bit_length())
            for expected_l,e in enumerate(r["shorter_exponents"],max(1,c.bit_length())):
                assert e["exponent"]==expected_l
                n=(1<<expected_l)-c
                if n==1:assert e["status"]=="terminal_one"
                else:
                    t,_=first_descent(n,100000)
                    assert t==e["first_descent_steps"]
                    finite+=1
        else:
            assert r["status"]=="negative_cycle_blocks_uniform_prefix"
            blocked+=1
            x=-c
            path=[x]
            s=0
            for j,bit in enumerate(word,1):
                assert x%2==int(bit)
                s+=int(bit)
                assert 3**s>(1<<j)
                x=step(x)
                assert x<0
                path.append(x)
            start=r["preperiod_steps"]
            cycle=path[start:-1]
            assert x==path[start]
            assert len(cycle)==r["period_steps"]
            cycle_odds=sum(z%2 for z in cycle)
            assert cycle_odds==r["period_odd_steps"]
            assert 3**cycle_odds>(1<<len(cycle))
            at=min(range(len(cycle)),key=lambda i:abs(cycle[i]))
            assert cycle[at:]+cycle[:at]==r["cycle"]
    assert finite==summary["finite_exceptions_checked"]
    return {"fixed_defect_uniform_certificates_checked":uniform,
            "fixed_defect_finite_exceptions_replayed":finite,
            "fixed_defect_structural_residuals_checked":blocked}


def main():
    started = time.monotonic()
    summary = json.loads((HERE / "uniform_motifs_summary.json").read_text())
    serialized = gzip.decompress((HERE / summary["certificate_file"]).read_bytes())
    assert hashlib.sha256(serialized).hexdigest() == summary["uncompressed_certificate_sha256"]
    certificates = json.loads(serialized)
    covered = set()
    finite_checked = 0
    for c in certificates:
        w, a, r0 = c["width"], int(c["motif_hex"],16), c["repetitions_from"]
        assert (w,a) not in covered
        covered.add((w,a))
        k, s = c["steps"], c["odd_steps"]
        word = c["parity_word"]
        assert len(word)==k and word.count("1")==s
        n0 = repeat_value(a,w,r0)
        assert n0 == int(c["least_covered_input_hex"],16)
        x=n0
        for bit in word:
            assert x % 2 == int(bit)
            x=step(x)
        assert x == int(c["least_endpoint_hex"],16) and x<n0
        assert 3**s < (1<<k)
        b = (1<<k)*x - 3**s*n0
        assert b == int(c["offset_hex"],16) and b>=0
        cutoff = max(2,b//((1<<k)-3**s)+1)
        assert cutoff==int(c["cutoff_hex"],16) and n0>=cutoff
        assert w*r0>=k
        # For every r>=r0, (2^w-1)N_r+a = a 2^(wr) is divisible
        # by 2^k. The odd denominator is invertible, so all N_r have
        # the same low k bits as this fully replayed representative.
        assert (((1<<w)-1)*n0+a) % (1<<k)==0
        assert len(c["shorter_repetitions"])==r0-1
        for expected_r, e in enumerate(c["shorter_repetitions"],1):
            assert e["repeats"]==expected_r
            n=repeat_value(a,w,expected_r)
            if n==1:
                assert e["status"]=="terminal_one"
            else:
                t,_=first_descent(n,summary["finite_exception_limit"])
                assert t==e["first_descent_steps"]
                finite_checked+=1
    expected={(w,a) for w in range(1,summary["max_width"]+1)
              for a in range(1,(1<<w)-1,2)}
    assert covered==expected
    assert finite_checked==summary["finite_exception_inputs_checked"]

    search=json.loads((HERE/"results.json").read_text())
    full_runs=[]
    for r in search["shortlist"]:
        n=rebuild(r["spec"])
        assert digest(n)==r["evaluation"]["initial_sha256"]
        x=n
        first=None
        basin=None
        max_bits=n.bit_length()
        for t in range(1,search["full_shortlist_step_limit"]+1):
            x=step(x)
            max_bits=max(max_bits,x.bit_length())
            if first is None and x<n:first=t
            if basin is None and x<=search["local_basin_inclusive"]:
                basin=(t,x)
            if x==1:break
        assert x==1
        e=r["full_evaluation"]
        assert first==e["first_descent_steps"]
        assert basin==(e["steps"],e["basin_entry"])
        assert max_bits==e["peak_bits"]
        full_runs.append({"initial_sha256":digest(n),"initial_bits":n.bit_length(),
                          "first_descent_steps":first,"basin_entry_steps":basin[0],
                          "steps_to_one":t,"peak_bits":max_bits})
    result={"uniform_motif_certificates_checked":len(certificates),
            "finite_exceptions_replayed":finite_checked,
            "motif_coverage_exact":True,
            "hardest_pattern_inputs_replayed_to_one":len(full_runs),
            "longest_verified_time_to_one":max(x["steps_to_one"] for x in full_runs),
            "full_runs":full_runs,
            "elapsed_seconds":round(time.monotonic()-started,3)}
    result.update(verify_fixed_defects())
    result["elapsed_seconds"]=round(time.monotonic()-started,3)
    (HERE/"verification.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="full_runs"}),flush=True)


if __name__=="__main__":main()
