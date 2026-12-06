#!/usr/bin/env python3
"""Exact finite search for smaller single-phase sources at Mersenne checkpoints."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path


def valuation_three(n):
    assert n > 0
    a = 0
    while n % 3 == 0:
        n //= 3
        a += 1
    return a


def replay_phase(m, a, b):
    x = m
    for _ in range(a):
        assert x % 2
        x = (3 * x + 1) // 2
    for _ in range(b):
        assert x % 2 == 0
        x //= 2
    assert x % 2
    return x


def forward_window(L):
    assert L >= 2
    n = (1 << L) - 1
    records, minima = [], {}
    tested_pairs = 0
    for P in range(1, L):
        q_cap = L - 1 - P
        if q_cap <= 0:
            break
        divisor = 2 * 3 ** (P - 1)
        if divisor >= q_cap:
            break
        # Largest b with 3^q_cap > 2^(q_cap+b), without logarithms.
        b_cap = (3**q_cap).bit_length() - 1 - q_cap
        if b_cap < divisor:
            break
        Y = (3**P << (L - P)) - 1
        records.append({"P": P, "b_multiple": divisor, "b_cap": b_cap,
                        "candidate_b_count": b_cap // divisor})
        for b in range(divisor, b_cap + 1, divisor):
            tested_pairs += 1
            numerator = (Y << b) + 1
            a = valuation_three(numerator)
            assert a >= P
            q = a - P
            if q <= 0 or 3**q <= 1 << (q + b):
                continue
            m = ((numerator // 3**a) << a) - 1
            assert 0 < m < n
            assert P < a <= L - 1 and b < q
            assert replay_phase(m, a, b) == Y
            original = n
            for _ in range(P):
                assert original % 2
                original = (3 * original + 1) // 2
            assert original == Y
            minima[(P, b)] = (m, a)
    # Exact certificate for the coarse all-checkpoint count < 9L/20.
    assert 20 * tested_pairs < 9 * L
    return records, minima, tested_pairs


def elementary_all_smaller_starts(L):
    """No window, congruence, or valuation restrictions are used here."""
    n = (1 << L) - 1
    checkpoints = {}
    x = n
    for P in range(1, L):
        assert x % 2
        x = (3 * x + 1) // 2
        checkpoints[x] = P
    minima = {}
    odd_prefix_hits = []
    for m in range(1, n, 2):
        x, a = m, 0
        while x % 2:
            x = (3 * x + 1) // 2
            a += 1
            if x in checkpoints:
                odd_prefix_hits.append((m, checkpoints[x], a))
        b = 0
        while x % 2 == 0:
            x //= 2
            b += 1
        if x in checkpoints:
            key = (checkpoints[x], b)
            value = (m, a)
            minima[key] = min(minima.get(key, value), value)
    assert not odd_prefix_hits
    return minima


def rectangular_parameter_control(L):
    """Enumerate every a<L, b<a at every checkpoint, without the new window."""
    n = (1 << L) - 1
    powers = [3**a for a in range(L)]
    minima = {}
    odd_prefix_hits = []
    for P in range(1, L):
        Y = (3**P << (L - P)) - 1
        for a in range(1, L):
            for b in range(a):
                numerator = (Y << b) + 1
                if numerator % powers[a]:
                    continue
                m = ((numerator // powers[a]) << a) - 1
                if not 0 < m < n:
                    continue
                if not b:
                    odd_prefix_hits.append((P, m, a))
                    continue
                assert replay_phase(m, a, b) == Y
                key, value = (P, b), (m, a)
                minima[key] = min(minima.get(key, value), value)
    assert not odd_prefix_hits
    return minima


def serialize_witness(L, key, value):
    P, b = key
    m, a = value
    return {
        "L": L, "P": P, "a": a, "b": b,
        "m_bits": m.bit_length(),
        "m_sha256_big_endian": sha256(m.to_bytes((m.bit_length() + 7) // 8, "big")).hexdigest(),
        "exact_source_expression": "2^a * (2^b * (3^P * 2^(L-P) - 1) + 1) / 3^a - 1",
    }


def main():
    out = Path(__file__).resolve().parent
    elementary_cases = []
    for L in range(2, 13):
        window, minima, pairs = forward_window(L)
        assert minima == elementary_all_smaller_starts(L)
        elementary_cases.append({"L": L, "candidate_pairs": pairs,
                                 "witnesses": len(minima)})

    control_L = 53
    _, control_minima, control_pairs = forward_window(control_L)
    assert control_minima == rectangular_parameter_control(control_L)
    assert (1, 2) in control_minima and control_minima[(1, 2)][1] == 5
    controls = [serialize_witness(control_L, key, value)
                for key, value in sorted(control_minima.items())]

    residual_records = []
    for r in range(1, 9):
        L = 2 * 3**r + 1
        window, minima, pairs = forward_window(L)
        assert [row["P"] for row in window] == list(range(1, r + 1))
        residual_records.append({
            "r": r, "L": L, "n_bits": L,
            "surviving_checkpoints": window,
            "candidate_pairs_exhausted": pairs,
            "witness_count": len(minima),
            "witnesses": [serialize_witness(L, key, value)
                          for key, value in sorted(minima.items())],
        })

    receipt = {
        "schema": "mersenne-forward-one-phase-window-v1",
        "status": "all_exact_checks_passed",
        "arithmetic": "unbounded integers only",
        "candidate_count_bound": "number of tested (P,b) pairs < 9*L/20, checked by integer cross multiplication in every call",
        "elementary_all_smaller_start_controls": elementary_cases,
        "positive_control_L": control_L,
        "positive_control_rectangular_parameter_comparison": True,
        "positive_control_candidate_pairs": control_pairs,
        "positive_control_witnesses": controls,
        "residual_family": "L=2*3^r+1, r=1,...,8",
        "residual_records": residual_records,
        "largest_materialized_input_bits": residual_records[-1]["n_bits"],
        "total_residual_candidate_pairs": sum(r["candidate_pairs_exhausted"] for r in residual_records),
        "total_residual_witnesses": sum(r["witness_count"] for r in residual_records),
        "scope": "complete one-phase inverse search at every initial odd checkpoint 1<=P<L for the stated eight inputs; no general nonexistence or nontermination claim",
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "note_sha256": sha256((out / "FORWARD_WINDOW.md").read_bytes()).hexdigest(),
    }
    (out / "window_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "status": receipt["status"],
        "positive_control_witnesses": controls,
        "residual_summary": [
            {key: record[key] for key in ("r", "L", "candidate_pairs_exhausted", "witness_count")}
            for record in residual_records
        ],
        "total_residual_candidate_pairs": receipt["total_residual_candidate_pairs"],
        "total_residual_witnesses": receipt["total_residual_witnesses"],
    }, indent=2))


if __name__ == "__main__":
    main()
