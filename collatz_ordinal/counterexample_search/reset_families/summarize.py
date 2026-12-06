"""Resolve finite-budget records using subsequent exact confirmations."""
from collections import Counter
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main():
    initial = [json.loads(line) for line in (ROOT/"results.jsonl").read_text().splitlines()]
    confirmations = json.loads((ROOT/"long_confirmations.json").read_text())
    resolved = {(r["j"],r["u"]):dict(r) for r in initial}
    for r in confirmations:
        if r["mode"] == "first":
            resolved[(r["j"],r["u"])].update(r)
    completed = list(resolved.values())
    full = [dict(r) for r in confirmations if r["mode"] == "converge"]
    for r in full:
        n = ((1 << (6*r["j"]+2))-13)//9
        digits = int((6*r["j"]+2)*math.log10(2)-math.log10(9))+1
        # Float proposes a digit count; this exact integer inequality certifies it.
        assert 10**(digits-1) <= n < 10**digits
        r["decimal_digits"] = digits
        r["ordinary_steps"] = r["shortcut_steps"]+r["odd_steps"]
    summary = {
        "unique_candidates":len(completed),
        "above_2_to_71":sum(r["input_bits"]>71 for r in completed),
        "initial_statuses":dict(Counter(r["status"] for r in initial)),
        "resolved_statuses":dict(Counter(r["status"] for r in completed)),
        "total_first_descent_shortcut_steps":sum(r["shortcut_steps"] for r in completed),
        "largest_completed_input_bits":max(r["input_bits"] for r in completed),
        "small_elementary_replays":sum(r.get("elementary_replay_verified",False) for r in completed),
        "full_convergence_checks":full,
        "initial_timeout_resolution":"The initial j=131078 time limit is superseded by exact first descent and convergence in long_confirmations.json.",
        "scope":"Finite patterned samples only; no uniform family convergence theorem or counterexample."
    }
    elementary = ROOT/"elementary_confirmations.json"
    if elementary.exists():
        summary["large_elementary_replays"] = json.loads(elementary.read_text())
    (ROOT/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps({"unique_candidates":len(completed),"resolved_statuses":summary["resolved_statuses"]},sort_keys=True))


if __name__ == "__main__":
    main()
