"""Record constructive polynomial collisions and valuation-reset examples."""
from __future__ import annotations

import json
from pathlib import Path

from .geometry import describe_switch, unbounded_reset
from .polynomial_barrier import construct_collision, check_collision


def multiply(first, second):
    result = [0] * (len(first) + len(second) - 1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            result[i + j] += a * b
    return result


def main() -> None:
    avoid = [1]
    for h in range(2, 11):
        a = 3 ** h
        d = 1 << (a.bit_length() - 1)
        avoid = multiply(avoid, (a - (1 << h), a - d))
    requests = [
        ("two_affine_counters", ((1, 1), (5, 1)), 4),
        ("nonlinear_counters", ((1, 1), (5, 1), (1, 0, 1), (-2, 0, 1), (3, -2, 5, 1)), 12),
        ("avoid_nine_centres", (avoid,), 8),
        ("precision_256", ((1 << 120, 1, 2), (-4,)), 256),
        ("no_valuation_counters", (), 8),
    ]
    witnesses = []
    for label, coefficients, residue_bits in requests:
        witness = construct_collision(coefficients, residue_bits)
        assert check_collision(witness)
        witnesses.append({"label": label, **witness})
    resets = [unbounded_reset(j) for j in (1, 2, 3, 10, 100)]
    regimes = [
        describe_switch("1", "11", 7),
        describe_switch("1", "110", 7),
        describe_switch("1", "110", 3),
        describe_switch("1", "1", 62, "0"),
    ]
    result = {
        "scope": "Uniform template obstruction and exact local switching geometry; no global termination conclusion.",
        "summary": {
            "polynomial_feature_collisions": len(witnesses),
            "collision_arithmetic_steps": sum(len(w["word"]) for w in witnesses),
            "unbounded_reset_family_examples": len(resets),
            "largest_reset_budget": max(w["reset_odd_budget"] for w in resets),
        },
        "collisions": witnesses,
        "reset_family": resets,
        "switch_regimes": regimes,
    }
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "summary": result["summary"],
        "small_collision": {k: v for k, v in witnesses[0].items()
                            if k in ("start", "endpoint", "word", "path", "common_features")},
        "output": str(path),
    }, indent=2))


if __name__ == "__main__":
    main()
