#!/usr/bin/env python3
"""Exact finite certificates for the ternary ancestor-depth theorems."""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
MAX_SOURCE = 656
EXPECTED = [
    (1, 1, 1, 2), (2, 2, 1, 3), (3, 3, 1, 5), (4, 5, 1, 6),
    (5, 7, 1, 8), (6, 11, 1, 9), (7, 17, 1, 10), (8, 25, 1, 12),
    (9, 38, 4096, 42), (10, 57, 4096, 44), (11, 86, 4096, 45),
    (12, 129, 4096, 46), (13, 194, 4096, 48), (14, 291, 4096, 49),
    (15, 437, 8192, 53), (16, 656, 8192, 54),
]


def step(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def rational(x: Fraction) -> dict:
    return {"numerator": x.numerator, "denominator": x.denominator}


def canonical_hash(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def make_certificates() -> list[dict]:
    certificates = []
    for a in range(1, MAX_SOURCE + 1):
        x, bits = a, []
        while x != 1:
            bits.append(str(x & 1))
            x = step(x)
            assert len(bits) < 10000, "No finite certificate obtained within construction bound."
        word = "".join(bits)
        certificates.append({"source": a, "first_hit_word": word,
                             "shortcut_steps": len(word), "odd_steps": word.count("1")})
    return certificates


def replay(x: int, word: str, *, first_hit: bool = False) -> int:
    for bit in word:
        assert bit in "01"
        if first_hit:
            assert x != 1, "Certificate continued after first hitting one."
        assert x % 2 == int(bit), ("Parity mismatch", x, bit)
        x = (3 * x + 1) // 2 if bit == "1" else x // 2
    return x


def verify_certificates(certificates: list[dict]) -> dict:
    assert len(certificates) == MAX_SOURCE
    assert [r["source"] for r in certificates] == list(range(1, MAX_SOURCE + 1))
    for record in certificates:
        word = record["first_hit_word"]
        assert record["shortcut_steps"] == len(word)
        assert record["odd_steps"] == word.count("1")
        assert replay(record["source"], word, first_hit=True) == 1
        if record["source"] == 1:
            assert word == ""
    summary = {
        "certificates": len(certificates),
        "total_shortcut_steps": sum(r["shortcut_steps"] for r in certificates),
        "total_odd_steps": sum(r["odd_steps"] for r in certificates),
        "maximum_shortcut_steps": max(r["shortcut_steps"] for r in certificates),
        "maximum_odd_steps": max(r["odd_steps"] for r in certificates),
        "canonical_certificates_sha256": canonical_hash(certificates),
    }
    assert summary["total_shortcut_steps"] == 24137
    assert summary["total_odd_steps"] == 11863
    assert summary["maximum_shortcut_steps"] == 92
    assert summary["maximum_odd_steps"] == 52
    return summary


def derive_thresholds(certificates: list[dict]) -> list[dict]:
    rows = []
    for R in range(1, 17):
        c = Fraction(3, 2) ** R
        K = c.numerator // c.denominator
        factors = [Fraction(2) ** (x["shortcut_steps"] - 2 * x["odd_steps"])
                   for x in certificates[:K]]
        mu = min(factors)
        witnesses = [x["source"] for x, f in zip(certificates[:K], factors) if f == mu]
        correction = max(c - 2, Fraction(0))
        ceiling_gap = K + 1 - c
        assert c.denominator == 2**R
        assert ceiling_gap >= Fraction(1, 2**R)
        assert correction / (2 * 3**R) < Fraction(1, 2 ** (R + 1)) < ceiling_gap

        def margin(S: int) -> Fraction:
            return mu * 4**S - c * 3**S - correction / 2

        S = R
        while margin(S) <= 0:
            S += 1
            assert S < 10000
        if S > R:
            assert margin(S - 1) <= 0
        assert margin(S + 1) > 0
        assert (R, K, mu.denominator, S) == EXPECTED[R - 1] and mu.numerator == 1

        # Check the lower-versus-upper suffix coefficient contradiction
        # for every certified auxiliary input that can have S odd steps.
        checked_auxiliaries = 0
        upper = c + correction / (2 * 3**S)
        for cert, factor in zip(certificates[:K], factors):
            h = cert["odd_steps"]
            if h > S:
                continue
            alpha = factor * Fraction(4, 3) ** S
            assert alpha >= mu * Fraction(4, 3) ** S > upper
            checked_auxiliaries += 1
        rows.append({
            "R": R, "K": K, "c": rational(c), "mu": rational(mu),
            "mu_witnesses": witnesses, "least_passing_S_at_least_R": S,
            "passing_margin": rational(margin(S)),
            "previous_margin": rational(margin(S - 1)) if S > R else None,
            "ceiling_gap": rational(ceiling_gap),
            "largest_ceiling_correction_S_equals_R": rational(correction / (2 * 3**R)),
            "admissible_auxiliaries_checked_at_threshold": checked_auxiliaries,
        })
    return rows


def check_arbitrary_inverse_words() -> dict:
    cases, prefixes = 0, 0
    for S in range(7):
        for q in range(1, 13):
            N = 1 + q * 3**S
            cases += 1
            states = [(N, 0, "")]
            for _depth in range(17):
                following = []
                for m, s, word in states:
                    assert m >= N
                    k = len(word)
                    assert (N - 1) % 3**s == 0
                    a = m - (1 << k) * ((N - 1) // 3**s)
                    assert a >= 1 and (m - a) % (1 << k) == 0
                    assert replay(a, word) == 1
                    alpha = Fraction(1 << k, 3**s)
                    assert alpha >= a >= 1
                    assert m == a + alpha * (N - 1)
                    prefixes += 1
                    following.append((2 * m, s, "0" + word))
                    if m % 3 == 2 and s < S:
                        parent = (2 * m - 1) // 3
                        assert parent > 0 and parent % 2 == 1
                        following.append((parent, s + 1, "1" + word))
                states = following
    assert (cases, prefixes) == (84, 26964)
    return {"target_modulus_cases": cases, "inverse_prefixes_replayed": prefixes,
            "maximum_word_length": 16, "S_range": [0, 6], "q_range": [1, 12]}


def check_suffix_lifts(certificates: list[dict]) -> dict:
    count = max_bits = 0
    for cert in certificates:
        a, k0, h0 = cert["source"], cert["shortcut_steps"], cert["odd_steps"]
        for loops in (0, 1, 3, 7):
            word = cert["first_hit_word"] + "10" * loops
            S, k = h0 + loops, k0 + 2 * loops
            assert word.count("1") == S and len(word) == k
            assert replay(a, word) == 1
            alpha = Fraction(1 << k, 3**S)
            assert alpha == Fraction(2) ** (k0 - 2 * h0) * Fraction(4, 3) ** S
            assert alpha >= a
            N = 1 + 2 * 3**S
            Y = a + (1 << (k + 1))
            assert Y == a + alpha * (N - 1)
            assert replay(Y, word) == N
            assert Y >= N
            max_bits = max(max_bits, N.bit_length(), Y.bit_length())
            count += 1
    assert count == 2624 and max_bits < 128
    return {"first_hit_plus_cycle_lifts": count, "terminal_cycle_counts": [0, 1, 3, 7],
            "maximum_constructed_integer_bits": max_bits}


def check_guard_example() -> dict:
    assert replay(27, "110") == 31
    assert (31 - 1) % 3 == 0 and (31 - 1) % 9 != 0
    assert 27 < 31 and "110".count("1") == 2
    assert Fraction(4) < Fraction(9, 2)
    assert Fraction(16) > Fraction(27, 2)
    return {"source": 27, "target": 31, "word": "110", "ternary_depth": 1,
            "odd_steps": 2, "R1_test_fails_at_S1": True, "R1_test_passes_at_S2": True}


def check_even_cut_control() -> dict:
    source, target, S, R = 202686975, 292528747, 9, 9
    prefix, suffix = "1" * 9, "0" + "10" * 9
    word = prefix + suffix
    assert source < target and target % 2 == 1
    assert (target - 1) % 3**S == 0
    assert word.count("1") == S + R and len(word) == 28
    Y = replay(source, prefix)
    assert Y == 7791968258 and Y % 2 == 0
    assert replay(Y, suffix) == target
    alpha = Fraction(1 << len(suffix), 3**S)
    a = Y - alpha * (target - 1)
    assert a == 2 and replay(2, suffix) == 1
    c, mu = Fraction(3, 2) ** R, Fraction(1, 4096)
    assert Y + 1 <= c * target
    assert mu * 4**S <= c * 3**S + max(c - 2, Fraction(0)) / 2
    return {"source": source, "target": target, "R": R, "S": S,
            "word": word, "cut_checkpoint": Y, "lifted_auxiliary": 2,
            "suffix_inverse_coefficient": rational(alpha),
            "strengthened_threshold_test_fails": True}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-receipt", action="store_true")
    args = parser.parse_args()
    path = HERE / "receipt.json"
    if args.verify_receipt:
        stored = json.loads(path.read_text())
        certificates = stored["first_hit_certificates"]
        summary = verify_certificates(certificates)
        thresholds = derive_thresholds(certificates)
        assert summary == stored["first_hit_summary"]
        assert thresholds == stored["thresholds"]
        for filename, expected_hash in stored["source_sha256"].items():
            assert hashlib.sha256((HERE / filename).read_bytes()).hexdigest() == expected_hash
        print(json.dumps({"status": "stored certificates and all thresholds verified without writing files",
                          "summary": summary}, sort_keys=True))
        return

    certificates = make_certificates()
    summary = verify_certificates(certificates)
    thresholds = derive_thresholds(certificates)
    inverse_checks = check_arbitrary_inverse_words()
    suffix_checks = check_suffix_lifts(certificates)
    guard_example = check_guard_example()
    even_cut_control = check_even_cut_control()
    receipt = {
        "date": "2026-12-06", "status": "all exact checks passed",
        "scope": "Finite first-hit proof dependencies and infinite ancestor-depth bounds; no new verification-interval claim.",
        "arithmetic": "arbitrary-precision integers and exact rational numbers",
        "first_hit_summary": summary, "first_hit_certificates": certificates,
        "thresholds": thresholds, "arbitrary_inverse_word_checks": inverse_checks,
        "suffix_lift_checks": suffix_checks, "threshold_guard_example": guard_example,
        "even_cut_and_auxiliary_control": even_cut_control,
        "materialized_astronomical_mersenne_inputs": False,
        "source_sha256": {filename: hashlib.sha256((HERE / filename).read_bytes()).hexdigest()
                          for filename in ["NOTE.md", "check_ancestry.py"]},
    }
    path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "first_hit_summary": summary,
                      "inverse_checks": inverse_checks, "suffix_checks": suffix_checks}, sort_keys=True))


if __name__ == "__main__":
    main()
