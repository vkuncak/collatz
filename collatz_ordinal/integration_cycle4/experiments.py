"""Exact full traces; the selector tier is fixed, not orbit-step fuel."""
from __future__ import annotations

import json
from pathlib import Path

from collatz_ordinal.integration_cycle2.compressed import audit_run
from collatz_ordinal.rewriting.rules import admin_potential
from collatz_ordinal.repeated_transfer.closure import select_certificate


def selector(n):
    return select_certificate(n, level=3).certificate


def main():
    runs = []
    for n in (27, 95, 159, 199, 231, 239, 303, 327, 359, 367,
              411, 415, 423, 447, 1819, 703, 927):
        selection = select_certificate(n, 3)
        for strategy in ("leftmost", "rightmost"):
            result = audit_run(n, selector, strategy)
            trace = result["trace"]
            result.update({
                "strategy": strategy, "maximum_selector_level": 3,
                "initial_certificate_source": selection.source,
                "arbitrary_orbit_fuel": None,
                "events": len(trace),
                "arithmetic_steps": sum(e["rule"] in ("fR->R", "tR->2R") for e in trace),
                "rewrites": sum(e["rule"] != "certificate renewal" for e in trace),
                "renewals": sum(e["rule"] == "certificate renewal" for e in trace),
                "renewals_with_residual_admin": sum(
                    e["rule"] == "certificate renewal" and admin_potential(e["before"]) > 0
                    for e in trace),
            })
            expected = "coverage_gap" if n in (703, 927) else "reached_one"
            assert result["status"] == expected
            runs.append(result)
    result = {
        "scope": "Selected full replays, with the existing finite event-limit safety check; no universal coverage claim.",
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
    print(json.dumps({"summary": result["summary"], "output": str(output)}, indent=2))


if __name__ == "__main__":
    main()
