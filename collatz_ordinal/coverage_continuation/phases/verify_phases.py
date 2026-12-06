#!/usr/bin/env python3
"""Independent elementary verifier for retained-maximal-phases-v1.

This module imports no synthesizer or existing Collatz component.  It uses
literal shortcut steps and per-bit affine updates, not valuation formulas,
modular inverses, logarithmic clipping, or closed phase formulas.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any


class VerificationError(ValueError):
    """An exact certificate obligation failed."""


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def _keys(obj: Any, expected: set[str], name: str) -> None:
    _require(type(obj) is dict and set(obj) == expected, f"{name}: schema keys")


def _int(value: Any, name: str, minimum: int = 0) -> None:
    _require(type(value) is int and value >= minimum, f"{name}: integer range")


def _affine(obj: Any, a: int, b: int, k: int, name: str) -> None:
    _keys(obj, {"A", "B", "k"}, name)
    for key in obj:
        _int(obj[key], f"{name}.{key}")
    _require(obj == {"A": a, "B": b, "k": k}, f"{name}: affine mismatch")


def _guard(obj: Any, value: int, bits: int, name: str) -> None:
    _keys(obj, {"residue", "bits"}, name)
    _int(obj["residue"], f"{name}.residue")
    _int(obj["bits"], f"{name}.bits")
    _require(obj["bits"] == bits, f"{name}: full maximality guard weakened")
    _require(obj["residue"] == value % (1 << bits), f"{name}: normalized residue")


def _ratio(obj: Any, num: int, den: int, name: str) -> None:
    _keys(obj, {"num", "den"}, name)
    _int(obj["num"], f"{name}.num")
    _int(obj["den"], f"{name}.den", 1)
    _require(obj == {"num": num, "den": den}, f"{name}: rational coordinate")


def _elementary_phase(start: int, target: int) -> dict[str, int | None]:
    current = start
    h = e = 0
    a = 1
    b = 0
    k = 0
    # A positive odd run ends: the denominator of current+1 loses one
    # factor of two per step.  The verifier nevertheless uses raw steps.
    while current % 2:
        current = (3 * current + 1) // 2
        a *= 3
        b = 3 * b + (1 << k)
        k += 1
        h += 1
        _require(current >= target, "odd run unexpectedly crosses target")
    peak = current
    first_t = None
    first_endpoint = None
    while current % 2 == 0:
        current //= 2
        e += 1
        if first_t is None and current < target:
            first_t = e
            first_endpoint = current
    return {"h": h, "e": e, "A": a, "B": b, "peak": peak,
            "full_endpoint": current, "first_t": first_t,
            "first_endpoint": first_endpoint}


def verify_certificate(certificate: Any) -> dict[str, Any]:
    _keys(certificate, {"schema", "start", "target", "phase_budget", "status",
                         "gap_reason", "phases", "endpoint", "consumed_steps",
                         "affine", "guard", "rho", "z"}, "certificate")
    c = certificate
    _require(c["schema"] == "retained-maximal-phases-v1", "schema version")
    _int(c["start"], "start", 2)
    _int(c["target"], "target", 2)
    _int(c["phase_budget"], "phase_budget")
    _int(c["endpoint"], "endpoint", 1)
    _int(c["consumed_steps"], "consumed_steps")
    _require(c["target"] == c["start"], "original target changed")
    _require(type(c["status"]) is str and c["status"] in {"descent", "gap"}, "status")
    _require(type(c["phases"]) is list, "phase list")
    _require(len(c["phases"]) <= c["phase_budget"], "phase budget exceeded")
    if c["status"] == "gap":
        _require(c["gap_reason"] == "phase_budget_exhausted", "gap reason")
        _require(len(c["phases"]) == c["phase_budget"], "gap before budget exhausted")
    else:
        _require(c["gap_reason"] is None, "descent has gap reason")
        _require(bool(c["phases"]), "descent has no executed phase")

    n = target = c["start"]
    current = n
    a = 1
    b = 0
    k = 0
    previous_guard = {"residue": 0, "bits": 0}
    first_descent = False
    phase_shapes = []
    for index, phase in enumerate(c["phases"]):
        name = f"phase[{index}]"
        _keys(phase, {"input", "odd_steps", "full_even_steps", "used_even_steps",
                      "peak", "full_endpoint", "endpoint", "full_affine",
                      "used_affine", "phase_guard", "original_guard"}, name)
        for key in ("input", "odd_steps", "full_even_steps", "used_even_steps",
                    "peak", "full_endpoint", "endpoint"):
            _int(phase[key], f"{name}.{key}")
        _require(not first_descent, "executed phase after first descent")
        _require(current >= target, "phase starts below original target")
        _require(phase["input"] == current, f"{name}: disconnected input")
        actual = _elementary_phase(current, target)
        h, e = actual["h"], actual["e"]
        assert type(h) is int and type(e) is int
        _require(e >= 1, f"{name}: empty even run")
        _require(phase["odd_steps"] == h, f"{name}: odd run not maximal")
        _require(phase["full_even_steps"] == e, f"{name}: even run not maximal")
        _require(phase["peak"] == actual["peak"], f"{name}: peak")
        _require(phase["full_endpoint"] == actual["full_endpoint"],
                 f"{name}: full endpoint")

        first_t = actual["first_t"]
        t = first_t if first_t is not None else e
        _require(phase["used_even_steps"] == t,
                 f"{name}: clipping is not the least original-target crossing")
        _require(1 <= t <= e, f"{name}: invalid clipping length")
        if first_t is not None:
            _require(index == len(c["phases"]) - 1,
                     "nonfinal phase already crosses original target")
            _require(c["status"] == "descent", "gap hides a first descent")
            first_descent = True
            endpoint = actual["first_endpoint"]
        else:
            endpoint = actual["full_endpoint"]
        _require(phase["endpoint"] == endpoint, f"{name}: used endpoint")

        phase_a, phase_b = actual["A"], actual["B"]
        assert type(phase_a) is int and type(phase_b) is int
        _affine(phase["full_affine"], phase_a, phase_b, h + e, name + ".full")
        _affine(phase["used_affine"], phase_a, phase_b, h + t, name + ".used")
        phase_bits = h + e + 1
        _guard(phase["phase_guard"], current, phase_bits, name + ".phase_guard")
        _require((phase_a * phase["phase_guard"]["residue"] + phase_b)
                 % (1 << phase_bits) == (1 << (h + e)),
                 f"{name}: phase guard lacks trailing odd bit")

        original_bits = k + phase_bits
        _guard(phase["original_guard"], n, original_bits, name + ".original_guard")
        r = phase["original_guard"]["residue"]
        _require((a * r + b) % (1 << original_bits)
                 == (1 << k) * phase["phase_guard"]["residue"],
                 f"{name}: full-guard pullback")
        _require(r % (1 << previous_guard["bits"]) == previous_guard["residue"],
                 f"{name}: original guards do not nest")
        previous_guard = phase["original_guard"]

        # Global affine coefficients are recomputed per parity bit, without
        # using the synthesizer's phase-composition formula.
        for _ in range(h):
            a *= 3
            b = 3 * b + (1 << k)
            k += 1
        k += t
        current = endpoint
        _require(a * n + b == current * (1 << k), f"{name}: global affine action")
        phase_shapes.append([h, e, t])

    _require((c["status"] == "descent") == first_descent, "final descent status")
    _require(c["endpoint"] == current, "final endpoint")
    _require(c["consumed_steps"] == k, "total executed steps")
    _affine(c["affine"], a, b, k, "aggregate")
    _guard(c["guard"], n, previous_guard["bits"], "aggregate guard")
    _require(c["guard"] == previous_guard, "aggregate guard lost full phase")
    _ratio(c["rho"], 1 << k, a, "rho")
    _ratio(c["z"], b, a, "z")
    rational_descent = (1 << k) * target > a * target + b
    _require(rational_descent == first_descent, "rational original-target inequality")
    _require((current < target) == first_descent, "endpoint original-target inequality")
    return {"status": c["status"], "phase_budget": c["phase_budget"],
            "phase_count": len(c["phases"]), "consumed_steps": k,
            "guard_bits": c["guard"]["bits"], "start_bits": n.bit_length(),
            "endpoint_bits": current.bit_length(), "phase_shapes": phase_shapes,
            "original_target_preserved": True, "first_descent_checked": first_descent}


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    certificate = json.loads(args.certificate.read_text())
    print(json.dumps(verify_certificate(certificate), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
