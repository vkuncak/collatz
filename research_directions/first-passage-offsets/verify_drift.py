#!/usr/bin/env python3
"""Exact finite controls for actual drift and affine normalization.

These compare direct shortcut iteration with odd-to-odd accumulation and
closed integer formulas. The general implications have written proofs;
this script does not prove a uniform residual balance assertion.
"""

from bisect import bisect_left
from fractions import Fraction
from pathlib import Path
import hashlib
import json


def shortcut(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def valuation(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def residual_controls():
    output = []
    for r in range(1, 6):
        length = 2 * 3 ** r + 1
        source = 2 ** length - 1
        c = 29 if r & 1 else 13
        checkpoint = (3 ** (length + 2) + c) // 64
        assert 64 * checkpoint == 3 ** (length + 2) + c
        x = source
        initial_odds = 0
        for _ in range(length + 6):
            initial_odds += x & 1
            x = shortcut(x)
        assert x == checkpoint and initial_odds == length + 2

        horizon = 4 * length
        odd_counts = [0]
        x = checkpoint
        for _ in range(horizon):
            odd_counts.append(odd_counts[-1] + (x & 1))
            x = shortcut(x)

        b = valuation(checkpoint)
        y0 = checkpoint >> b
        y = y0
        partial = numerator = 0
        odd_times = [b]
        threshold_count = 17 * length // 8
        steps = 0
        affine_checks = 0
        while odd_times[-1] < horizon or steps < threshold_count:
            exponent = valuation(3 * y + 1)
            numerator = 3 * numerator + (1 << partial)
            partial += exponent
            y = (3 * y + 1) >> exponent
            steps += 1
            odd_times.append(b + partial)
            assert y & 1
            assert (1 << partial) * y == 3 ** steps * y0 + numerator
            f = Fraction(numerator, 1 << partial)
            g = Fraction(-numerator, 3 ** steps)
            assert f == -Fraction(3 ** steps, 1 << partial) * g
            assert ((1 << (b + 6 + partial)) * y
                    == 3 ** (length + 2 + steps) + c * 3 ** steps
                    + (1 << (b + 6)) * numerator)
            modulus = 3 ** (length + 2 + steps)
            rhs = (numerator * pow(1 << partial, -1, modulus)
                   + c * 3 ** steps * pow(1 << (b + 6 + partial), -1, modulus))
            assert (y - rhs) % modulus == 0
            affine_checks += 4

        for q, actual in enumerate(odd_counts):
            assert actual == bisect_left(odd_times, q)
        assert (odd_counts[horizon] <= threshold_count) == (
            odd_times[threshold_count] >= horizon)
        assert 25 * length + 16 <= 32 * length
        assert 4 * length <= 3 * source
        assert 3 ** 25 < 2 ** 40
        output.append({"r": r, "L": length, "renewal_equalities": horizon + 1,
                       "odd_checkpoint_identities": affine_checks,
                       "balance_equivalence": True})
    return output


def robust_controls():
    checked = triggered = 0
    for source in range(2, 130):
        x = source
        odds = 0
        descended = False
        for time in range(1, 65):
            odds += x & 1
            x = shortcut(x)
            descended |= x < source
            # Integer comparison for the proposed strict inequality.
            lhs = 3 ** odds * (3 * source + 1) ** odds
            rhs = 2 ** time * (3 * source) ** odds
            if lhs < rhs:
                assert descended
                triggered += 1
            if not descended:
                assert Fraction(x, source) <= Fraction(lhs, rhs)
            checked += 1
    return {"actual_prefixes": checked, "criterion_triggered": triggered}


def main():
    proof = Path(__file__).with_name("DRIFT.md")
    receipt = {"status": "passed", "scope": __doc__.strip(),
               "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
               "residual_controls": residual_controls(),
               "robust_multiplier_controls": robust_controls()}
    Path(__file__).with_name("drift_receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
