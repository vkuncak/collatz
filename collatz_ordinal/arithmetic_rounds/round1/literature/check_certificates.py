#!/usr/bin/env python3
"""Exact controls for the Round 1 literature audit and elementary theorem.

Uses only the Python standard library and imports no repository implementation.
All checked assertions here use exact elementary integer arguments.
The separate Round 2 certificate records the Rhin-dependent extension.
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


def inverse_controls() -> dict:
    counts = {
        "words": 0,
        "general_cofactor_instances": 0,
        "general_cofactor_integral_instances_replayed": 0,
        "general_cofactor_necessity_budget_instances": 0,
    }
    for t in range(1, 12):
        for mask in range(1 << t):
            bits, q, beta = word_data(t, mask)
            counts["words"] += 1
            beta_max = (1 << (t - q)) * (3**q - (1 << q))
            assert 0 <= beta <= beta_max
            for L in (t, t + 1, t + 2):
                N = (1 << L) - 1
                for K in range(1, 8):
                    Y = K * (1 << L) - 1
                    numerator = (1 << t) * Y - beta
                    counts["general_cofactor_instances"] += 1
                    if numerator % (3**q):
                        continue
                    m = numerator // (3**q)
                    assert m > 0
                    contraction = K * (1 << t) < 3**q
                    if contraction:
                        assert m < N
                    if (1 << L) >= 3**q * ((1 << (t - q)) - 1):
                        assert (m < N) == contraction
                        counts["general_cofactor_necessity_budget_instances"] += 1
                    assert replay(m, bits) == Y
                    counts["general_cofactor_integral_instances_replayed"] += 1
    counts["max_word_length"] = 11
    counts["general_K_range"] = [1, 7]
    counts["L_values_per_t"] = "t,t+1,t+2"
    return counts


def auxiliary_controls() -> dict:
    # Arbitrarily long all-odd prefixes are an exact family, not an empirical
    # assertion about the existence of a divergent orbit.
    all_odd_cases = 0
    for L in range(1, 65):
        value = (1 << L) - 1
        for j in range(L):
            assert value & 1
            value = (3 * value + 1) // 2
            assert value == 3 ** (j + 1) * (1 << (L - j - 1)) - 1
            all_odd_cases += 1

    # The already established uniform family is separated from resonance.
    A, D = 1 << 22, 3**14
    assert 7 * D < 8 * A
    assert 9 * A < 8 * D
    assert D - A == 588665

    # Fixed-rank, fixed-coefficient groups can contain solutions of arbitrarily
    # large height when the group itself varies: tuple (2^T,1-2^T).
    ess_examples = []
    for T in (1, 10, 100, 1000):
        x, y = 1 << T, 1 - (1 << T)
        assert x != 0 and y != 0 and x + y == 1
        ess_examples.append({"T": T, "height_numerator_bits": x.bit_length()})
    return {
        "all_odd_prefix_steps": all_odd_cases,
        "uniform_family_multiplier_interval": "7/8 < 2^22/3^14 < 8/9",
        "ess_uniform_height_counterexamples": ess_examples,
    }


def main() -> None:
    receipt = {
        "status": "passed",
        "arithmetic": "exact integers and fractions only; no floating point",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "inverse_controls": inverse_controls(),
        "auxiliary_controls": auxiliary_controls(),
    }
    destination = Path(__file__).with_name("certificate.json")
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "status": receipt["status"],
        **receipt["inverse_controls"],
        "receipt": str(destination),
    }, indent=2))


if __name__ == "__main__":
    main()
