#!/usr/bin/env python3
"""Finite-budget maximal-phase certificates with an immutable original target.

Standard-library-only implementation.  No prior research/production component
is imported.  ``synthesize`` checks its output using the separate elementary
verifier before returning it.  Integer fields in the JSON schema are exact
integers; ``k`` and guard ``bits`` encode powers of two without decimal strings.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

SCHEMA = "retained-maximal-phases-v1"


def _natural(value: int, name: str, minimum: int = 0) -> None:
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer at least {minimum}")


def _v2(positive: int) -> int:
    if positive <= 0:
        raise ValueError("valuation input must be positive")
    return (positive & -positive).bit_length() - 1


def _affine(a: int, b: int, k: int) -> dict[str, int]:
    return {"A": a, "B": b, "k": k}


def _build(start: int, phase_budget: int) -> dict[str, Any]:
    _natural(start, "start", 2)
    _natural(phase_budget, "phase_budget")
    target = start
    current = start
    a = 1
    b = 0
    k = 0
    guard = {"residue": 0, "bits": 0}
    phases = []
    status = "gap"

    for _ in range(phase_budget):
        # Every phase begins at or above the unchanged original target.
        assert current >= target
        h = _v2(current + 1) if current & 1 else 0
        phase_a = 3**h
        phase_b = phase_a - (1 << h)
        peak = (phase_a * current + phase_b) >> h
        e = _v2(peak)
        assert e >= 1
        full_endpoint = peak >> e
        full_k = h + e

        # The final odd bit is a guard bit, not an executed step.
        phase_bits = full_k + 1
        phase_modulus = 1 << phase_bits
        residue = (((1 << full_k) - phase_b)
                   * pow(phase_a, -1, phase_modulus)) % phase_modulus
        phase_guard = {"residue": residue, "bits": phase_bits}

        # Pull the FULL phase guard back through the preceding used prefix.
        original_bits = k + phase_bits
        original_modulus = 1 << original_bits
        original_residue = (((1 << k) * residue - b)
                            * pow(a, -1, original_modulus)) % original_modulus
        original_guard = {"residue": original_residue, "bits": original_bits}
        assert original_residue % (1 << guard["bits"]) == guard["residue"]
        assert start % original_modulus == original_residue

        if full_endpoint < target:
            # Least t with peak / 2**t < target; retains the full phase guard.
            t = (peak // target).bit_length()
            assert 1 <= t <= e
            status = "descent"
        else:
            t = e

        used_k = h + t
        endpoint = peak >> t
        phases.append({
            "input": current,
            "odd_steps": h,
            "full_even_steps": e,
            "used_even_steps": t,
            "peak": peak,
            "full_endpoint": full_endpoint,
            "endpoint": endpoint,
            "full_affine": _affine(phase_a, phase_b, full_k),
            "used_affine": _affine(phase_a, phase_b, used_k),
            "phase_guard": phase_guard,
            "original_guard": original_guard,
        })
        b = phase_a * b + phase_b * (1 << k)
        a *= phase_a
        k += used_k
        current = endpoint
        guard = original_guard
        if status == "descent":
            break

    return {
        "schema": SCHEMA,
        "start": start,
        "target": target,
        "phase_budget": phase_budget,
        "status": status,
        "gap_reason": "phase_budget_exhausted" if status == "gap" else None,
        "phases": phases,
        "endpoint": current,
        "consumed_steps": k,
        "affine": _affine(a, b, k),
        "guard": guard,
        "rho": {"num": 1 << k, "den": a},
        "z": {"num": b, "den": a},
    }


def synthesize(start: int, phase_budget: int) -> dict[str, Any]:
    """Return independently checked descent or explicit finite-budget gap.

    ``start >= 2`` and ``phase_budget >= 0`` must be genuine integers, not
    booleans.  A gap certifies absence of first descent throughout exactly
    the requested number of maximal phases; it asserts nothing afterward.
    """
    certificate = _build(start, phase_budget)
    if __package__:
        from .verify_phases import verify_certificate
    else:
        from verify_phases import verify_certificate
    verify_certificate(certificate)
    return certificate


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--start", type=lambda s: int(s, 0))
    inputs.add_argument("--reset-j", type=int,
                        help="use (2**(6*j+2)-13)//9, j >= 1")
    parser.add_argument("--phases", type=int, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.reset_j is not None:
        _natural(args.reset_j, "reset_j", 1)
        start = ((1 << (6 * args.reset_j + 2)) - 13) // 9
    else:
        start = args.start
    certificate = synthesize(start, args.phases)
    encoded = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    if args.output is None:
        print(encoded, end="")
    else:
        args.output.write_text(encoded)
        print(json.dumps({"status": certificate["status"],
                          "phase_count": len(certificate["phases"]),
                          "consumed_steps": certificate["consumed_steps"],
                          "certificate": str(args.output)}, sort_keys=True))


if __name__ == "__main__":
    main()
