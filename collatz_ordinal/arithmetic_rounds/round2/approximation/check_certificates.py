#!/usr/bin/env python3
"""Exact finite certificates for the Round 2 Rhin transfer.

Uses only the Python standard library and imports no repository implementation.
The large-exponent part of the power-gap theorem depends on the explicitly
identified Rhin input; checking finite cases does not prove that input.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path


def word_data(t: int, mask: int) -> tuple[tuple[int, ...], int, int]:
    """Chronological bits and the exact F_Q(x)=(3^q*x+beta)/2^t."""
    bits = tuple((mask >> i) & 1 for i in range(t))
    q = beta = 0
    for i, bit in enumerate(bits):
        if bit:
            beta = 3 * beta + (1 << i)
            q += 1
    return bits, q, beta


def replay(source: int, bits: tuple[int, ...]) -> int:
    assert source > 0
    value = source
    for bit in bits:
        assert value & 1 == bit, (source, bits, value, bit)
        value = (3 * value + 1) // 2 if bit else value // 2
        assert value > 0
    return value


def power_gap_certificate() -> dict:
    rows = []
    for b in range(2, 128):
        p = 3**b
        a = p.bit_length()  # least a with 2^a>3^b; equality is impossible.
        assert (1 << (a - 1)) < p < (1 << a)
        scaled_margin = ((1 << a) - p) * (1 << b) - p
        assert scaled_margin > 0, (a, b, scaled_margin)
        rows.append({"b": b, "a": a, "scaled_margin": scaled_margin})

    # For b=1 the only positive-gap exception is (a,b)=(2,1).
    assert ((1 << 2) - 3) * 2 < 3
    assert ((1 << 3) - 3) * 2 > 3

    # Rhin gives Lambda >= a^(-13.3) > (2*b)^(-14) when a<2*b.
    # The presumed small power gap implies a<2*b for every b>=2.
    assert (1 << 128) > (2 * 128)**14
    assert 2 * (1 - Fraction(14, 129)) > 1
    assert 129**14 < 2 * 128**14
    return {
        "finite_b_range": [2, 127],
        "finite_cases": len(rows),
        "sole_positive_gap_exception_for_b1": [2, 1],
        "large_b_base": 128,
        "external_input": "Rhin bound, explicitly stated in Siefken 2015 Proposition 31",
        "rows": rows,
    }


def inverse_controls() -> dict:
    counts = {
        "words": 0,
        "power_three_instances": 0,
        "power_three_integral_instances_replayed": 0,
    }
    for t in range(1, 12):
        for mask in range(1 << t):
            bits, q, beta = word_data(t, mask)
            counts["words"] += 1
            beta_max = (1 << (t - q)) * (3**q - (1 << q))
            assert 0 <= beta <= beta_max
            for L in (t, t + 1, t + 2):
                N = (1 << L) - 1
                for h in range(0, t + 1):
                    K = 3**h
                    Y = K * (1 << L) - 1
                    numerator = (1 << t) * Y - beta
                    counts["power_three_instances"] += 1
                    if numerator % (3**q):
                        continue
                    m = numerator // (3**q)
                    assert m > 0
                    assert (m < N) == (K * (1 << t) < 3**q)
                    assert replay(m, bits) == Y
                    counts["power_three_integral_instances_replayed"] += 1
    counts["max_word_length"] = 11
    counts["power_three_h_range_per_t"] = "0..t"
    counts["L_values_per_t"] = "t,t+1,t+2"
    return counts


def main() -> None:
    receipt = {
        "status": "passed",
        "arithmetic": "exact integers and fractions only; no floating point",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "power_gap": power_gap_certificate(),
        "inverse_controls": inverse_controls(),
    }
    destination = Path(__file__).with_name("certificate.json")
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "status": receipt["status"],
        "finite_power_gap_cases": receipt["power_gap"]["finite_cases"],
        **receipt["inverse_controls"],
        "receipt": str(destination),
    }, indent=2))


if __name__ == "__main__":
    main()
