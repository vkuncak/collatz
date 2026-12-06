"""Independent exact verifier of the infinite motif/fixed-defect exclusions.

No search code is imported. The finite certificates establish the hypotheses
of a uniform residue-class descent lemma; shorter exceptions are replayed
one shortcut step at a time. Completeness of both finite parameter catalogs
is checked, not assumed from the reported aggregate counts.
"""
from __future__ import annotations

import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def affine(word: str) -> tuple[int, int, int, int]:
    a, b, denominator, odds = 1, 0, 1, 0
    for bit in word:
        assert bit in "01"
        if bit == "1":
            a, b, odds = 3*a, 3*b+denominator, odds+1
        denominator *= 2
    return a, b, denominator, odds


def first_descent(n: int) -> int:
    assert n > 1
    current = n
    for steps in range(1, 100_001):
        current = (3*current+1)//2 if current & 1 else current//2
        if current < n:
            return steps
    raise AssertionError("finite exception did not descend")


def load(name: str) -> tuple[list, str]:
    payload = gzip.decompress((HERE/"pattern_search"/name).read_bytes())
    return json.loads(payload), hashlib.sha256(payload).hexdigest()


def verify_motifs() -> dict:
    records, digest = load("uniform_motif_certificates.json.gz")
    expected = {(w, a) for w in range(1,17) for a in range(1,1<<w,2) if a != (1<<w)-1}
    seen, exceptions, terminals = set(), 0, 0
    for record in records:
        width, motif = record["width"], int(record["motif_hex"],16)
        key = (width,motif)
        assert key in expected and key not in seen
        seen.add(key)
        word = record["parity_word"]
        a,b,d,odds = affine(word)
        assert a < d and len(word)==record["steps"] and odds==record["odd_steps"]
        assert b==int(record["offset_hex"],16)
        # The affine parity residue must equal the stable repeated-digit residue.
        residue = (-b*pow(a,-1,d))%d
        assert residue == (-motif*pow((1<<width)-1,-1,d))%d
        r0=record["repetitions_from"]
        assert r0>=1 and width*r0>=len(word)
        n0=motif*((1<<(width*r0))-1)//((1<<width)-1)
        assert n0==int(record["least_covered_input_hex"],16) and n0>1
        assert (d-a)*n0>b and (a*n0+b)%d==0
        assert (a*n0+b)//d==int(record["least_endpoint_hex"],16)
        shorter=record["shorter_repetitions"]
        assert [r["repeats"] for r in shorter]==list(range(1,r0))
        for item in shorter:
            n=motif*((1<<(width*item["repeats"]))-1)//((1<<width)-1)
            if n==1:
                assert item["status"]=="terminal_one"
                terminals+=1
            else:
                assert first_descent(n)==item["first_descent_steps"]
                exceptions+=1
    assert seen==expected
    return {"status":"passed", "certified_families":len(seen),
            "elementary_shorter_replays":exceptions, "terminal_one_cases":terminals,
            "uncompressed_certificate_sha256":digest}


def verify_defects() -> dict:
    records,digest=load("fixed_defect_certificates.json.gz")
    expected=set(range(1,65536,2))
    seen,residuals=set(),[]
    exceptions=terminals=certified=0
    for record in records:
        c=record["defect"]
        assert c in expected and c not in seen
        seen.add(c)
        word=record["parity_word"]
        a,b,d,odds=affine(word)
        if record["status"]=="uniform_first_descent":
            assert a<d and len(word)==record["steps"] and odds==record["odd_steps"]
            assert b==int(record["offset_hex"],16)
            assert (-b*pow(a,-1,d))%d == (-c)%d
            l0=record["exponent_from"]
            assert l0>=len(word) and l0>=c.bit_length()
            n0=(1<<l0)-c
            assert n0>1 and (d-a)*n0>b
            shorter=record["shorter_exponents"]
            assert [r["exponent"] for r in shorter]==list(range(max(1,c.bit_length()),l0))
            for item in shorter:
                n=(1<<item["exponent"])-c
                if n==1:
                    assert item["status"]=="terminal_one"
                    terminals+=1
                else:
                    assert first_descent(n)==item["first_descent_steps"]
                    exceptions+=1
            certified+=1
        else:
            assert record["status"]=="negative_cycle_blocks_uniform_prefix"
            assert record["preperiod_steps"]==0
            n=-c
            pa,pd=1,1
            for bit in word:
                assert str(n&1)==bit
                if bit=="1":
                    n=(3*n+1)//2
                    pa*=3
                else:
                    n//=2
                pd*=2
                assert pa>=pd
            assert n==-c and a>d
            residuals.append(c)
    assert seen==expected and sorted(residuals)==[1,5,17]
    return {"status":"passed", "certified_families":certified,
            "residual_defects":sorted(residuals), "elementary_shorter_replays":exceptions,
            "terminal_one_cases":terminals,"uncompressed_certificate_sha256":digest}


def main() -> None:
    result={"status":"passed", "search_code_imported":False,
            "motifs":verify_motifs(),"fixed_defects":verify_defects()}
    (HERE/"uniform_independent_review.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))


if __name__=="__main__":main()
