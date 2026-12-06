"""Reproduce the exact large-input searches recorded in this component."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent


def build() -> None:
    subprocess.run(["g++", "-O3", "-std=c++17", str(HERE/"large_patterns.cpp"),
                    "-lgmpxx", "-lgmp", "-o", str(HERE/"large_patterns")], check=True)


def batch(encodings: list[str], filename: str) -> list[dict]:
    path=HERE/filename
    with path.open("w") as output:
        subprocess.run([str(HERE/"large_patterns"), "--batch", "120"],
                       input="\n".join(encodings)+"\n", text=True, stdout=output, check=True)
    rows=[json.loads(line) for line in path.read_text().splitlines()]
    assert [r["encoding"] for r in rows]==encodings
    return rows


def critical() -> list[dict]:
    source=HERE.parent/"theory"/"critical_prefix_candidates.json"
    saved=json.loads(source.read_text())
    rows=[]
    for case in saved["cases"]:
        for representative in case["representatives"]:
            n=int(representative["start_hex"],16)
            encoding="integer:0x"+format(n,"x")
            prefix=json.loads(subprocess.check_output(
                [str(HERE/"large_patterns"),"--advance",encoding,str(case["prefix_length"])],text=True))
            assert prefix["odd_steps"]==case["odd_count"]
            assert int(prefix["endpoint_hex"],16)==int(representative["prefix_endpoint_hex"],16)
            result=json.loads(subprocess.check_output([str(HERE/"large_patterns"),encoding,"120"],text=True))
            result["encoding"]=f"critical_prefix:{case['prefix_length']}:lift:{representative['lift']}"
            result["prefix_endpoint_independently_checked"]=True
            result["input_hex_sha256"]=hashlib.sha256(format(n,"x").encode()).hexdigest()
            rows.append(result)
    result={"source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"cases":rows}
    (HERE/"critical_prefix_results.json").write_text(json.dumps(result,indent=2)+"\n")
    return rows


def main() -> None:
    parser=argparse.ArgumentParser()
    parser.add_argument("suite",choices=["large","shadows","odd","critical","survivors"])
    parser.add_argument("--build",action="store_true")
    args=parser.parse_args()
    if args.build:build()
    started=time.monotonic()
    if args.suite=="large":
        encodings=["reset:65542","reset:131078","mersenne:1000000", "nines:100000",
                   "nines:1000000","repunit:1000000","repeat:11100011:125000",
                   "lift:111001:1000000","lift:111110100:1000000"]
        rows=batch(encodings,"large_pattern_results.jsonl")
    elif args.suite=="shadows":
        rows=batch([f"defect:{exponent}:{c}" for exponent in (1000000,10000000)
                    for c in (1,5,17)],"negative_cycle_shadow_results.jsonl")
    elif args.suite=="critical":
        rows=critical()
    elif args.suite=="survivors":
        rows=batch(["defect:10000005:1","defect:10000001:5","defect:10000001:17"],
                   "coalescence_filtered_large_results.jsonl")
    else:
        encodings=[f"defect:{exponent}:{c}" for exponent in range(75,10002,2)
                   for c in (1,5,17) if not(c==1 and exponent%6==5)]
        encodings += [f"defect:10000003:{c}" for c in (1,5,17)]
        rows=batch(encodings,"odd_exponent_results.jsonl")
        summary={"scope":"All odd exponents 75 through 10001 for defects 5 and 17; Mersenne also requires L not 5 mod 6; additional L=10000003 for all three.",
                 "count":len(rows),"statuses":dict(Counter(r["status"] for r in rows)),
                 "all_above_2pow73":all(r["above_2pow73"] for r in rows),
                 "shortcut_steps_total":sum(r["shortcut_steps"] for r in rows),
                 "largest_cases":[r for r in rows if r["initial_bits"]>10000000],
                 "hardest_small":max((r for r in rows if r["initial_bits"]<=10001),key=lambda r:r["shortcut_steps"]),
                 "elapsed_seconds":time.monotonic()-started}
        (HERE/"odd_exponent_summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps({"suite":args.suite,"count":len(rows),
                      "statuses":dict(Counter(r["status"] for r in rows)),
                      "elapsed_seconds":time.monotonic()-started}))


if __name__=="__main__":main()
