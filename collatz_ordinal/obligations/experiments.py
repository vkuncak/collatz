"""Small reproducible records of exact local progress and its switching limit.

Run from the research bundle root:
    python -m collatz_ordinal.obligations.experiments
"""

from __future__ import annotations

import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import shortcut
from .pumps import ExpandingBlock, collapse, local_features


def main() -> None:
    cases = [
        ("1", 31),
        ("110", 27),
        ("110", 59),
        ("101", 57),
        ("111", 63),
        ("11", 15),
        ("1101", 91),
        ("011", 54),
        ("1", 2),
        ("110", (1 << 60) - 5),
    ]
    records = []
    for word, start in cases:
        result = collapse(word, start)
        block = ExpandingBlock.from_word(word)
        current = start
        observed = []
        for _ in range(result.shortcut_steps):
            observed.append(str(current % 2))
            current = shortcut(current)
        if "".join(observed) != word * result.repeats or current != result.endpoint:
            raise AssertionError("closed macro disagrees with direct shortcut arithmetic")
        if block.rank(result.endpoint) != 0 or block.compatible(result.endpoint):
            raise AssertionError("maximal macro has not exhausted this fixed block")
        records.append({
            **result.as_dict(),
            "affine_multiplier": block.multiplier,
            "affine_denominator": block.denominator,
            "affine_offset": block.offset,
            "defect_coefficient": block.delta,
            "direct_parities_and_endpoint_verified": True,
            "next_copy_compatible": False,
            "interpretation": "no copy initially available" if result.repeats == 0
                              else "this fixed expanding block is exhausted",
        })

    path = [12, 6, 3, 5, 8]
    if any(shortcut(first) != second for first, second in zip(path, path[1:])):
        raise AssertionError("claimed collision path is not a shortcut trajectory")
    features = [local_features(n) for n in path]
    if features[0] != features[-1]:
        raise AssertionError("claimed endpoint feature collision failed")
    result = {
        "scope": "exact exhaustion of consecutive copies of one fixed expanding parity block",
        "map_convention": "shortcut C on positive inputs, stopped at 1; local macro inputs must exceed 1",
        "verification": {
            "collapse_instances": len(records),
            "complete_block_copies": sum(record["repeats"] for record in records),
            "shortcut_steps_checked": sum(record["shortcut_steps"] for record in records),
            "zero_copy_instances": sum(record["repeats"] == 0 for record in records),
            "collision_path_edges_checked": len(path) - 1,
        },
        "collapses": records,
        "feature_collision": {
            "path": path,
            "feature_definition": ["v2(n+1)", "floor(v2(n+5)/3)", "bit_length(n)"],
            "features": features,
            "equal_endpoint_features": True,
            "consequence": "no function of this tuple alone can strictly decrease on every shortcut step",
        },
        "remaining_obligation": (
            "Each fixed expanding block has an independently total finite local run. "
            "The experiment gives no bound on switching between different blocks, "
            "no strict global rank across those switches, and no global coverage or "
            "Collatz termination theorem."
        ),
    }
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        **result["verification"],
        "P1_at31_endpoint": records[0]["endpoint"],
        "P110_at27_endpoint": records[1]["endpoint"],
        "collision_endpoint_features": features[0],
        "output": str(destination),
    }, indent=2))


if __name__ == "__main__":
    main()
