"""Inspect the repeated tail/connector grammar; this is not a public selector."""
from collections import Counter
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def v2(n):
    assert n > 0
    return (n & -n).bit_length()-1


def inspect(j, cap=1000):
    n = ((1 << (6*j+2))-13)//9
    x = n
    tails = connectors = bits = 0
    phases, trace = [], []
    for iteration in range(cap):
        if x % 4 == 3:
            a = v2(x+1)
            y = (3**a*((x+1)>>a)-1)//2
            bits += a+1
            phases.append(a)
            if y % 2 == 0:
                assert y > x >= n
                return {"j":j,"status":"extra_even_inside_expanding_phase",
                        "tails":tails,"connectors":connectors,"consumed_steps":bits,
                        "pending_phases":phases,"further_even_steps":v2(y),
                        "trace":trace}
            x = y
            if v2(x-1)//2 == 0:
                continue
        elif tails == 0:
            raise AssertionError("reset input must start with expansion")
        q = v2(x-1)//2
        assert q > 0
        x = 1+3**q*((x-1)>>(2*q))
        bits += 2*q
        tails += 1
        trace.append({"phases":phases,"tail":q})
        phases = []
        if x < n:
            return {"j":j,"status":"descent_at_tail","tails":tails,
                    "connectors":connectors,"consumed_steps":bits,"trace":trace}
        if x % 2 == 0:
            b = v2(x)
            x >>= b
            bits += b
            connectors += 1
            trace[-1]["connector"] = b
            if x < n:
                return {"j":j,"status":"descent_at_connector","tails":tails,
                        "connectors":connectors,"consumed_steps":bits,"trace":trace}
    return {"j":j,"status":"stage_budget","tails":tails,"trace":trace}


def main():
    # Modular identities used in the infinite-subfamily proof in REPORT.md.
    assert pow(3,229,4096) == 2419
    assert pow(3,3072,4096) == 1
    records = [inspect(6+32*k) for k in range(256)]
    with (ROOT/"morphology_results.jsonl").open("w") as f:
        for record in records:
            f.write(json.dumps(record,sort_keys=True)+"\n")
    print(json.dumps({"count":len(records),"statuses":dict(Counter(r["status"] for r in records)),
                      "max_tails_before_gap":max(r["tails"] for r in records),
                      "modular_obstruction_j":"j = 38 (mod 512)"},sort_keys=True))


if __name__ == "__main__":
    main()
