"""Replay the extended structural selector with both compressed rankings."""
from __future__ import annotations

import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import select_known_certificate
from collatz_ordinal.rewriting.rules import admin_potential, decode, encode_binary
from collatz_ordinal.transport.transport import select_certificate
from .compressed import audit_run


def extended_selector(n: int):
    return select_certificate(n, fallback_steps=0).certificate


def main() -> None:
    runs = []
    cases = [(n, None) for n in (7, 27, 31, 95)]
    cases += [(decode(word), word) for word in ("Lf1R", "Lt2R", "L120R", "L22R")]
    for label, selector in (("cycle1_structural", select_known_certificate),
                            ("cycle2_structural", extended_selector)):
        selected_cases = cases if label == "cycle2_structural" else cases[:4]
        for n, initial_word in selected_cases:
            for strategy in ("leftmost", "rightmost"):
                result = audit_run(n, selector, strategy, initial_word)
                trace = result["trace"]
                result.update({
                    "selector": label,
                    "strategy": strategy,
                    "initial_word": initial_word or encode_binary(n),
                    "fallback_steps": 0,
                    "events": len(trace),
                    "rewrites": sum(e["rule"] != "certificate renewal" for e in trace),
                    "arithmetic_steps": sum(e["rule"] in ("fR->R", "tR->2R") for e in trace),
                    "renewals": sum(e["rule"] == "certificate renewal" for e in trace),
                    "renewals_with_residual_admin_work": sum(
                        e["rule"] == "certificate renewal" and admin_potential(e["before"]) > 0
                        for e in trace),
                })
                if label == "cycle2_structural" and n in (7, 27):
                    assert result["status"] == "reached_one"
                if n in (31, 95):
                    assert result["status"] == "coverage_gap"
                runs.append(result)
    result = {
        "scope": "Exact comparisons on bounded runs; structural coverage remains incomplete.",
        "ranks": {
            "work": "A(word)+S(decode(word),remaining), exact unit decrease on rewrites",
            "ordinal": "omega*anchor+work < omega^2",
            "natural": "sum_{2<=m<anchor}(selected_suffix_cost(m)+1)+work",
            "selector_requirement": "fixed, deterministic, independently total; may report a gap",
        },
        "summary": {
            "runs": len(runs),
            "events_checked": sum(r["events"] for r in runs),
            "rewrites_checked": sum(r["rewrites"] for r in runs),
            "renewals_checked": sum(r["renewals"] for r in runs),
            "reached_one": sum(r["status"] == "reached_one" for r in runs),
            "coverage_gap": sum(r["status"] == "coverage_gap" for r in runs),
            "event_limit": sum(r["status"] == "event_limit" for r in runs),
        },
        "runs": runs,
    }
    output = Path(__file__).with_name("results.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"summary": result["summary"], "runs": [
        {k: v for k, v in r.items() if k != "trace"} for r in runs
    ], "output": str(output)}, indent=2))


if __name__ == "__main__":
    main()
