#!/usr/bin/env python3
"""Exact controls of the new affine countermodels, not Collatz trajectories."""

from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parent


def v2_fraction(x):
    x = F(x)
    assert x
    a, b = abs(x.numerator), x.denominator
    return (a & -a).bit_length() - (b & -b).bit_length()


def audit_recurrence(k, start, groups, simple_start):
    b, c = 2**k, 3**k
    q = F(b, c)
    x, slope, total = start, F(1), F(0)
    assert start >= b
    for j in range(groups):
        digit = (-x) % b
        assert 0 <= digit < b
        assert max(abs(digit), 1) <= b
        assert F(-digit) != q - 1
        weighted = slope * digit
        assert 0 <= weighted < b
        if simple_start:
            if j == 0:
                assert digit == 0
            else:
                assert weighted < F(b * b, c)
        next_x = c * ((x + digit) // b)
        assert (x + digit) % b == 0
        assert next_x == c * ((x + b - 1) // b)
        assert next_x > x >= start
        assert F(next_x) >= F(c, b) * x
        assert F(x) == -digit + q * next_x
        total += weighted
        slope *= q
        x = next_x
        assert start + total == slope * x
        assert v2_fraction(slope * x) >= (j + 1) * k
    return groups


def main():
    simple_controls = sum(audit_recurrence(k, 2**k, 12, True) for k in range(1, 33))
    checkpoint_controls = 0
    checkpoint_scales = []
    for r in range(1, 7):
        k = 2 * 3**r + 1
        correction = 29 if r % 2 else 13
        numerator = 3 ** (k + 2) + correction
        assert numerator % 64 == 0
        checkpoint = numerator // 64
        assert 2**k < checkpoint < 3**k
        checkpoint_controls += audit_recurrence(k, checkpoint, 8, False)
        checkpoint_scales.append(k)

    for k in range(1, 65):
        radicand = 2 * 4**k
        y = isqrt(radicand)
        assert y * y <= radicand < (y + 1) * (y + 1)
        assert 0 < y < 2 ** (k + 1)

    receipt = {
        "status": "passed",
        "scope": "Exact finite controls of the explicitly non-Collatz affine countermodels. Infinite claims and field nonmembership use written proofs.",
        "simple_scales": [1, 32],
        "simple_groups_per_scale": 12,
        "simple_recurrence_controls": simple_controls,
        "checkpoint_indices": [1, 6],
        "checkpoint_scales": checkpoint_scales,
        "checkpoint_groups_per_scale": 8,
        "checkpoint_recurrence_controls": checkpoint_controls,
        "integer_sqrt_height_controls": 64,
        "not_actual_collatz": "Every inverse slope is 2^k/3^k, but its integer offset -u_j differs from the unique all-odd offset 2^k/3^k-1.",
        "hashes": {name: sha256((ROOT / name).read_bytes()).hexdigest() for name in ["NEXT_INTERFACE.md", "verify_next_interface.py"]},
    }
    (ROOT / "next_interface_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: receipt[key] for key in ["status", "simple_recurrence_controls", "checkpoint_recurrence_controls", "integer_sqrt_height_controls"]}, sort_keys=True))


if __name__ == "__main__":
    main()
