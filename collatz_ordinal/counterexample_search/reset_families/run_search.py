"""Reproducible finite exact searches and independent elementary replays."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parent


def candidate(j: int, u: int = 0) -> int:
    numerator = (1 << (6*j+2)) * (36*u+1) - 13
    assert numerator % 9 == 0
    return numerator // 9


def elementary_first_descent(n: int, limit: int) -> dict:
    """Independently replay each actual shortcut step, without phase formulas."""
    x = n
    peak = n
    odds = 0
    for k in range(1, limit+1):
        odd = x & 1
        odds += odd
        x = (3*x+1)//2 if odd else x//2
        peak = max(peak, x)
        if x < n:
            return {"status": "first_descent", "shortcut_steps": k,
                    "odd_steps": odds, "maximum_bits": peak.bit_length(),
                    "endpoint_bits": x.bit_length(), "endpoint": x}
    return {"status": "step_budget"}


def run(j: int, u: int, seconds: float, phases: int) -> dict:
    p = subprocess.run([str(ROOT/"reset_search"), str(j), str(u), str(seconds),
                        str(phases)], text=True, capture_output=True, check=True)
    return json.loads(p.stdout)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--dense", type=int, default=256)
    parser.add_argument("--max-power", type=int, default=17)
    parser.add_argument("--core-count", type=int, default=128)
    parser.add_argument("--seconds", type=float, default=30.0)
    parser.add_argument("--phases", type=int, default=10000000)
    parser.add_argument("--output", default="results.jsonl")
    args = parser.parse_args()
    subprocess.run(["gcc", "-O3", "-Wall", "-Wextra", str(ROOT/"reset_search.c"),
                    "-lgmp", "-o", str(ROOT/"reset_search")], check=True)
    cases = [(6+32*k, 0, "dense_residual") for k in range(args.dense)]
    cases += [(2**k+6, 0, "long_residual") for k in range(5,args.max_power+1)]
    cases += [(j,u,"related_core") for j in (38,70,102,262,1030)
              for u in range(1,args.core_count+1)]
    seen = set()
    total = 0
    began = time.monotonic()
    with (ROOT/args.output).open("w") as out:
        for j,u,family in cases:
            if (j,u) in seen:
                continue
            seen.add((j,u))
            record = run(j,u,args.seconds,args.phases)
            record["family"] = family
            record["symbolic_input"] = f"(2^{6*j+2}*{36*u+1}-13)/9"
            if j <= 262 and u <= 4 and record["status"] == "first_descent":
                elementary = elementary_first_descent(candidate(j,u), record["shortcut_steps"])
                for key in ("status","shortcut_steps","odd_steps","maximum_bits","endpoint_bits"):
                    assert elementary[key] == record[key], (key,j,u,elementary,record)
                endpoint = elementary.pop("endpoint")
                record["elementary_replay_verified"] = True
                record["endpoint_sha256_hex"] = hashlib.sha256(format(endpoint,"x").encode()).hexdigest()
            out.write(json.dumps(record, sort_keys=True)+"\n")
            out.flush()
            total += 1
            if total % 32 == 0 or family == "long_residual" or record["status"] != "first_descent":
                print(json.dumps({"completed":total,"elapsed":round(time.monotonic()-began,3),"latest":record}),flush=True)
    print(json.dumps({"completed":total,"elapsed":round(time.monotonic()-began,3),"output":str(ROOT/args.output)}),flush=True)


if __name__ == "__main__":
    main()
