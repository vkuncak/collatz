#!/usr/bin/env python3
"""Complete two-phase existence at the residual family's second checkpoint.

The proof in NOTE.md reduces the search to at most r even-length
candidates, one for each K=1..r. Modular exponentiation avoids building
the doubly exponential original input. Print JSON only unless --output
is explicitly supplied.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import sys


def v3(n: int) -> int:
    assert n != 0
    n, result = abs(n), 0
    while n % 3 == 0:
        n //= 3
        result += 1
    return result


def surplus_lower_bound(r: int) -> int:
    assert r >= 1
    h = r + 2
    left, right = 3**h, 2 ** (h - 1) * 3 ** (r + 1)
    while left <= right:
        h += 1
        left *= 3
        right *= 2
    assert h >= r + 2
    assert 3**h > 2 ** (h - 1) * 3 ** (r + 1)
    assert 3 ** (h - 1) <= 2 ** (h - 2) * 3 ** (r + 1)
    return h


def endpoint_residue(K: int, c: int, precision: int) -> int:
    modulus = 3**precision
    return (3**K * pow(2, c, modulus) - 1) % modulus


def bounded_even_exponent(K: int, c: int, depth: int, cap: int,
                          stats: Counter) -> int | None:
    """The unique b<=cap with 3**depth | 2**b Z+1, if it exists."""
    assert depth > K and cap >= 1
    target_modulus = 3**depth
    target = endpoint_residue(K, c, depth)
    # Integrality through level K holds exactly at b=0 mod 2*3^(K-1).
    level, modulus = K, 3**K
    residue, period = 0, 2 * 3 ** (K - 1)
    while True:
        first = residue if residue else period
        if first > cap:
            stats["empty_bounded_exponent_classes"] += 1
            return None
        if level >= depth:
            assert first + period > cap
            assert (pow(2, first, target_modulus) * target + 1) % target_modulus == 0
            return first
        if first + period > cap:
            stats["single_exponent_precision_checks"] += 1
            if (pow(2, first, target_modulus) * target + 1) % target_modulus:
                stats["single_exponents_rejected"] += 1
                return None
            return first
        next_modulus = modulus * 3
        base = pow(2, residue, next_modulus)
        increment = pow(2, period, next_modulus)
        endpoint = target % next_modulus
        powers = (1, increment, increment * increment % next_modulus)
        digits = [j for j in range(3)
                  if (base * powers[j] * endpoint + 1) % next_modulus == 0]
        assert len(digits) == 1
        residue += digits[0] * period
        period *= 3
        modulus = next_modulus
        level += 1
        stats["ternary_lift_levels"] += 1


def bounded_valuation(K: int, c: int, b: int, known: int,
                      cap: int, stats: Counter) -> int:
    assert known <= cap
    depth = known
    while depth < cap:
        modulus = 3 ** (depth + 1)
        residue = (3**K * pow(2, b + c, modulus) - pow(2, b, modulus) + 1) % modulus
        stats["additional_valuation_digits"] += 1
        if residue:
            return depth
        depth += 1
    stats["valuations_capped_at_source_odd_bound"] += 1
    return depth


def decide(r: int) -> dict:
    assert r >= 1
    L = 2 * 3**r + 1
    D = 5 if r % 2 else 4
    h0 = surplus_lower_bound(r)
    cap, stats = L - 2, Counter()
    surviving_classes = []
    witnesses = []
    for K in range(1, r + 1):
        c, minimum_a = L + 1 - K, K + h0
        if minimum_a > L - 1:
            stats["odd_depth_does_not_fit"] += 1
            continue
        assert 2 * 3 ** (minimum_a - 1) > cap
        b = bounded_even_exponent(K, c, minimum_a, cap, stats)
        if b is None:
            continue
        assert b % 2 == 0 and v3(b) == K - 1
        a = bounded_valuation(K, c, b, minimum_a, L - 1, stats)
        h = a - K
        # If b>=h, then 2^(h+b+1)>3^h immediately. This shortcut
        # avoids constructing a huge power when a residue b is enormous.
        contracting = b < h and 3**h > 2 ** (h + b + 1)
        record = {"K": K, "a": a, "b": b, "c": c, "d": D,
                  "surplus_h": h, "strict_slope_test": contracting}
        surviving_classes.append(record)
        if contracting:
            # Divisibility has been established and the positive inverse
            # source exists even when its expanded digits are impractical.
            witnesses.append(record)
    return {"r": r, "L": L, "D": D,
            "minimum_surplus_h": h0, "K_classes": r,
            "status": "found" if witnesses else "gap",
            "search_complete": True,
            "surviving_required_depth_classes": surviving_classes,
            "witness_parameters": witnesses,
            "stats": dict(sorted(stats.items())),
            "scope": "All two complete inverse phases at W_r, by the proved nonresonant exclusion and complete resonant exponent lifting."}


def elementary_phase(start: int) -> tuple[int, int, int]:
    assert start > 0 and start % 2
    n, a, b = start, 0, 0
    while n % 2:
        n = (3 * n + 1) // 2
        a += 1
    while not n % 2:
        n //= 2
        b += 1
    return n, a, b


def local_algebra_checks() -> dict:
    path = Path(__file__).resolve().parents[2] / "round1/variable_phases/verify_classification.py"
    spec = importlib.util.spec_from_file_location("round1_classification_checks", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.run_checks()


def exponent_lifting_controls() -> dict:
    """Compare bounded lifting with plain modular exponent enumeration."""
    checked = nonempty = valuation_checks = 0
    stats = Counter()
    for K in range(1, 5):
        for c in range(1, 13):
            Z = 3**K * 2**c - 1
            for depth in range(K + 1, K + 4):
                modulus = 3**depth
                period = 2 * 3 ** (depth - 1)
                caps = sorted({1, 2, 3, min(7, period - 1),
                               min(31, period - 1), period - 1})
                for cap in caps:
                    expected = [b for b in range(1, cap + 1)
                                if (pow(2, b, modulus) * Z + 1) % modulus == 0]
                    assert len(expected) <= 1
                    actual = bounded_even_exponent(K, c, depth, cap, stats)
                    assert actual == (expected[0] if expected else None)
                    if actual is not None:
                        nonempty += 1
                        precision_cap = depth + 4
                        valuation = bounded_valuation(K, c, actual, depth,
                                                       precision_cap, stats)
                        assert valuation == min(v3((Z << actual) + 1), precision_cap)
                        valuation_checks += 1
                    checked += 1
    # A contracting general-L path exercises the nonempty solver branch
    # at the same large endpoint shape as the residual computation.
    L, K = 2449, 1
    c = L + 1 - K
    b = bounded_even_exponent(K, c, 10, L - 2, stats)
    assert b == 4
    a = bounded_valuation(K, c, b, 10, L - 1, stats)
    assert a >= 11 and 3 ** (a - K) > 2 ** (a - K + b + 1)
    Z = 3**K * 2**c - 1
    source = (((Z << b) + 1) // 3**a << a) - 1
    assert 0 < source < 2**L - 1
    assert elementary_phase(source) == (Z, a, b)
    return {"bounded_classes_compared_with_plain_enumeration": checked,
            "nonempty_classes": nonempty,
            "exact_valuation_comparisons": valuation_checks,
            "positive_general_L_control": {"L": L, "K": K, "a": a,
                                           "b": b, "c": c},
            "stats": dict(sorted(stats.items()))}


def compare_previous_complete_search(records: dict[int, dict]) -> dict:
    path = Path(__file__).resolve().parents[3] / "arithmetic_reductions/two_phase.py"
    spec = importlib.util.spec_from_file_location("round1_prior_two_phase", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    comparisons = []
    for r in range(1, 9):
        row = records[r]
        L, D = row["L"], row["D"]
        N = 2**L - 1
        W = (3 ** (L + 1) - 1) // 2**D
        prior = module.search_two_phase(N, W)
        assert prior["search_complete"] and prior["minimum_proved"]
        assert prior["status"] == row["status"]
        for witness in row["witness_parameters"]:
            K, a, b, c = (witness[name] for name in ("K", "a", "b", "c"))
            Z = 2**c * 3**K - 1
            numerator = (Z << b) + 1
            assert numerator % 3**a == 0
            source = (numerator // 3**a << a) - 1
            assert 0 < source < N
            assert elementary_phase(source) == (Z, a, b)
            assert elementary_phase(Z) == (W, c, D)
        comparisons.append({"r": r, "status": prior["status"],
                            "complete": True, "prior_stats": prior["stats"]})
    return {"production_module_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "cases": comparisons}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-r", type=int, default=32)
    parser.add_argument("--extra-r", type=int, nargs="*", default=[48, 64, 96, 128])
    parser.add_argument("--skip-prior-comparison", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    assert args.max_r >= 8 and all(r >= 1 for r in args.extra_r)
    parameters = sorted(set(range(1, args.max_r + 1)) | set(args.extra_r))
    rows = {r: decide(r) for r in parameters}
    summary = {
        "status": "passed", "parameter_values": parameters,
        "complete_two_phase_decisions": len(rows),
        "total_K_classes": sum(row["K_classes"] for row in rows.values()),
        "found_parameters": [r for r, row in rows.items() if row["status"] == "found"],
        "local_algebra_checks": local_algebra_checks(),
        "exponent_lifting_controls": exponent_lifting_controls(),
        "decisions": list(rows.values()),
        "uniform_no_solution_claimed": False,
        "universal_collatz_coverage_claimed": False,
        "new_lean_proof_claimed": False,
    }
    if not args.skip_prior_comparison:
        summary["previous_complete_search_comparison"] = compare_previous_complete_search(rows)
    summary["source_sha256"] = {name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
                                for name in ("NOTE.md", Path(__file__).name)}
    output = json.dumps(summary, indent=2) + "\n"
    if args.output:
        args.output.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
