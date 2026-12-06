"""Exact and symbolic call-rank checks; no Collatz-coverage assumption."""

from dataclasses import asdict
import json
from pathlib import Path

from collatz_ordinal.bounded_call_ranks.ranks import (
    Call, RankTooLarge, actual_phase_setup, check_dependency, rank,
    verify_integer_edge,
)
from collatz_ordinal.call_height.models import maximal_capped_path


def run() -> dict:
    growth = []
    for level in (0, 1, 2, 3, 8, 16, 64, 1000, 1_000_000):
        call = Call("resolve", level, 27)
        row = {"call": asdict(call)}
        for scheme in ("exact", "upper"):
            expression = rank(call, scheme)
            result = expression.as_dict()
            try:
                value = expression.materialize()
            except RankTooLarge:
                result["numeric_materialization"] = "not_requested_beyond_display_budget"
            else:
                result["numeric_materialization"] = "evaluated"
                result["value_bit_length"] = value.bit_length()
                if value.bit_length() <= 4096:
                    result["value"] = value
            row[scheme] = result
        growth.append(row)

    large_level = 1_000_000
    large_edges = [
        (Call("resolve", large_level, 27), Call("resolve", large_level - 1, 27)),
        (Call("resolve", large_level, 27), Call("drain", large_level, 729, 27)),
        (Call("drain", large_level, 729, 27), Call("resolve", large_level - 1, 729)),
        (Call("drain", large_level, 729, 27), Call("drain", large_level, 728, 27)),
    ]
    symbolic = []
    for parent, child in large_edges:
        checked = check_dependency(parent, child)
        if not checked.accepted:
            raise AssertionError("a large symbolic edge failed")
        symbolic.append({"parent": asdict(parent), "child": asdict(child),
                         "parent_rank": rank(parent).as_dict(), "child_rank": rank(child).as_dict(),
                         "check": checked.as_dict()})

    path = maximal_capped_path(Call("resolve", 3, 2), lambda n: n * n)
    for parent, child in zip(path, path[1:]):
        checked = check_dependency(parent, child)
        if not checked.accepted or not checked.proof.exact_drop_is_one or not verify_integer_edge(parent, child):
            raise AssertionError("the claimed maximal path failed an independent rank check")
    start = path[0]
    unbounded_parent, unbounded_child = Call("resolve", 1, 3), Call("drain", 1, 10, 3)
    return {
        "scope": "Dependency heights for a precisely bounded abstract graph; not runtime, return-event monotonicity, or universal Collatz coverage.",
        "carrier": "All positive currents and anchors; only setup is restricted by y<=N^2.",
        "graph_height": "omega",
        "unbounded_setup_graph_height_for_comparison": "omega^2",
        "rank_growth": growth,
        "large_symbolic_edges": symbolic,
        "attained_maximal_path": {
            "start": asdict(start), "exact_rank": rank(start).materialize(),
            "edge_count": len(path) - 1, "every_exact_drop_is_one": True,
            "first_states": [asdict(call) for call in path[:8]],
            "last_states": [asdict(call) for call in path[-5:]],
        },
        "actual_phase_bounds": [actual_phase_setup(3, n) for n in
                                [3, 7, 15, 27, 31, 303, 1819, 305147, (1 << 63) - 1]],
        "unbounded_setup_negative_control": {
            "parent": asdict(unbounded_parent), "child": asdict(unbounded_child),
            "parent_exact_rank": rank(unbounded_parent).materialize(),
            "child_exact_rank": rank(unbounded_child).materialize(),
            "bounded_checker": check_dependency(unbounded_parent, unbounded_child).as_dict(),
            "reason": "This is a valid unbounded setup but violates the quadratic cap and does not decrease the bounded-model rank.",
        },
        "formal_boundary": "The bounded/unbounded intrinsic rank theorems are formalized in formal_cycle8. The concrete Collatz phase-growth and clipped-setup inclusion are paper/integer-code results here.",
    }


if __name__ == "__main__":
    result = run()
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"symbolic_edges": len(result["large_symbolic_edges"]),
                      "actual_phase_examples": len(result["actual_phase_bounds"]),
                      "maximal_path_edges": result["attained_maximal_path"]["edge_count"],
                      "output": str(destination)}, indent=2))
