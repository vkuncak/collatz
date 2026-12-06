"""Exact full traces using the new nonrecursive switching selector."""
from __future__ import annotations

import json
from pathlib import Path

from collatz_ordinal.integration_cycle2.compressed import audit_run
from collatz_ordinal.rewriting.rules import admin_potential
from collatz_ordinal.switching_families.families import select_certificate


def selector(n):
    return select_certificate(n, fallback_steps=0).certificate


def main():
    runs = []
    for n in (7, 27, 31, 39, 47, 59, 63, 71, 79, 91, 95, 159, 1819):
        selection = select_certificate(n, fallback_steps=0)
        for strategy in ("leftmost", "rightmost"):
            result = audit_run(n, selector, strategy)
            trace = result["trace"]
            result.update({
                "strategy": strategy, "initial_certificate_source": selection.source,
                "fallback_steps": 0,
                "events": len(trace),
                "arithmetic_steps": sum(e["rule"] in ("fR->R", "tR->2R") for e in trace),
                "rewrites": sum(e["rule"] != "certificate renewal" for e in trace),
                "renewals": sum(e["rule"] == "certificate renewal" for e in trace),
                "renewals_with_residual_admin": sum(
                    e["rule"] == "certificate renewal" and admin_potential(e["before"]) > 0
                    for e in trace),
            })
            expected = "coverage_gap" if n in (159, 1819) else "reached_one"
            assert result["status"] == expected
            runs.append(result)
    result = {
        "scope": "Selected bounded full replays; universal selector coverage remains open.",
        "rank_implementation": "Unchanged cycle2 exact-work, omega-squared, and natural rankings.",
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
    print(json.dumps({
        "summary": result["summary"],
        "runs": [{k: v for k, v in r.items() if k != "trace"} for r in runs],
        "output": str(output),
    }, indent=2))


if __name__ == "__main__":
    main()
