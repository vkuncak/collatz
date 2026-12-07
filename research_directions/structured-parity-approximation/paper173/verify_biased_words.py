#!/usr/bin/env python3
"""Exact finite controls for the high-bias/high-complexity construction.

This checks a finite construction, not an actual residual trajectory or
the Subspace Theorem. General claims use the proof in BIASED_WORDS.md.
"""

from hashlib import sha256
import json
from pathlib import Path


def de_bruijn(order: int) -> str:
    """Euler circuit on the graph of (order-1)-bit words."""
    mask = (1 << (order - 1)) - 1
    next_edge = [0] * (mask + 1)
    stack = [(0, None)]
    reverse_bits = []
    while stack:
        vertex, incoming = stack[-1]
        if next_edge[vertex] < 2:
            bit = next_edge[vertex]
            next_edge[vertex] += 1
            stack.append((((vertex << 1) | bit) & mask, bit))
        else:
            stack.pop()
            if incoming is not None:
                reverse_bits.append(str(incoming))
    return "".join(reversed(reverse_bits))


def parity_residue(word: str) -> int:
    modulus = 1 << len(word)
    value = 0
    ones = 0
    for position, bit in enumerate(word):
        if bit == "1":
            ones += 1
            value -= (1 << position) * pow(3**ones, -1, modulus)
    return value % modulus


def main() -> None:
    here = Path(__file__).resolve().parent
    controls = 0
    edges = 0
    construction_hashes = {}
    fixtures = []
    for m in range(1, 13):
        cycle = de_bruijn(m)
        linear = cycle + cycle[: m - 1]
        assert len(cycle) == 1 << m
        factors = {linear[i : i + m] for i in range(1 << m)}
        assert len(factors) == 1 << m
        edges += 1 << m
        construction_hashes[str(m)] = sha256(cycle.encode()).hexdigest()
        for K in range(2, 33):
            if K * m > len(linear):
                continue
            u = linear[: K * m]
            w = "".join("11" + bit for bit in u)
            n = 3 * m
            expected = (K - 1) * m + 1
            aligned = {w[3 * i : 3 * i + n] for i in range(expected)}
            all_factors = {w[i : i + n] for i in range(len(w) - n + 1)}
            assert len(w) == K * n
            assert len(aligned) == expected
            assert len(all_factors) >= expected
            assert 3 * w.count("1") >= 2 * len(w)
            assert 32 * w.count("1") > 17 * len(w)
            controls += 1
            if (m, K) in {(2, 2), (4, 4), (6, 8)}:
                residue = parity_residue(w)
                start = residue or (1 << len(w))
                state = start
                for bit in w:
                    assert state % 2 == int(bit)
                    state = (3 * state + 1) // 2 if state % 2 else state // 2
                fixtures.append({
                    "m": m, "K": K, "n": n, "window_length": len(w),
                    "ones": w.count("1"), "factor_count": len(all_factors),
                    "aligned_factor_count": len(aligned),
                    "realizing_positive_integer": str(start),
                    "realizing_integer_log2_floor": start.bit_length() - 1,
                    "word_sha256": sha256(w.encode()).hexdigest(),
                })
    receipt = {
        "status": "passed",
        "scope": "Finite controls for the independently proved combinatorial obstruction; no source-height match, residual trajectory, or deep-theorem verification.",
        "orders": [1, 12], "K_range": [2, 32],
        "de_bruijn_edges_checked": edges,
        "coded_word_controls": controls,
        "cycle_sha256": construction_hashes,
        "positive_integer_cylinder_fixtures": fixtures,
        "sha256": {name: sha256((here / name).read_bytes()).hexdigest()
                   for name in ("BIASED_WORDS.md", "verify_biased_words.py")},
    }
    (here / "biased_words_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "coded_word_controls": controls,
                      "de_bruijn_edges_checked": edges,
                      "positive_integer_cylinder_fixtures": len(fixtures)}))


if __name__ == "__main__":
    main()
