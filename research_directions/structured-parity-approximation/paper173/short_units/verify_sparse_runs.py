#!/usr/bin/env python3
"""Exact algebra controls for the qualitative sparse-run theorem.

These controls test affine identities and their actual integer interface.
They do not test or certify the asymptotic Subspace-Theorem conclusion.
Only Python's standard library is used.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


def v2(value: int) -> int:
    assert value != 0
    value = abs(value)
    return (value & -value).bit_length() - 1


def forward_coefficients(word):
    """F_W(x)=(3**s*x+beta)/2**len(W), by forward composition."""
    s = 0
    beta = 0
    for position, bit in enumerate(word):
        if bit:
            beta = 3 * beta + (1 << position)
            s += 1
    return s, beta


def inverse_composition(word):
    """Compose the elementary inverse affine maps in reverse order."""
    slope = Fraction(1)
    offset = Fraction(0)
    for bit in reversed(word):
        if bit:
            slope = Fraction(2, 3) * slope
            offset = (2 * offset - 1) / 3
        else:
            slope *= 2
            offset *= 2
    return slope, offset


def run_boundaries(word):
    out = []
    pos = 0
    while pos < len(word):
        if word[pos] == 0:
            pos += 1
            continue
        start = pos
        while pos < len(word) and word[pos] == 1:
            pos += 1
        out.append((start, pos))
    return out


def boundary_offset(word):
    """Compute run-end minus run-start slopes from independent counts."""
    counts = [0]
    for bit in word:
        counts.append(counts[-1] + bit)
    slopes = [
        Fraction(1 << index, 3 ** counts[index])
        for index in range(len(word) + 1)
    ]
    spans = run_boundaries(word)
    value = sum(
        (slopes[end] - slopes[start] for start, end in spans),
        Fraction(0),
    )
    for start, end in spans:
        assert slopes[end] < slopes[start]
    return value, slopes, spans


def exhaustive_words(max_length=12):
    word_count = 0
    boundary_terms = 0
    slope_checks = 0
    digest = sha256()
    for size in range(max_length + 1):
        for word in product((0, 1), repeat=size):
            s, beta = forward_coefficients(word)
            expected_slope = Fraction(1 << size, 3 ** s)
            expected_offset = Fraction(-beta, 3 ** s)
            inverse_slope, inverse_offset = inverse_composition(word)
            from_runs, slopes, spans = boundary_offset(word)
            assert inverse_slope == expected_slope
            assert inverse_offset == expected_offset == from_runs
            assert beta <= 3 ** size - 2 ** size
            for slope in slopes:
                assert slope <= 2 ** size
                assert max(abs(slope.numerator), slope.denominator) <= 3 ** size
                slope_checks += 1
            encoded = (
                "".join(map(str, word))
                + ":"
                + str(expected_offset)
                + "\n"
            )
            digest.update(encoded.encode())
            word_count += 1
            boundary_terms += 2 * len(spans)
    return {
        "maximum_word_length": max_length,
        "all_binary_words_including_empty": word_count,
        "signed_unit_terms_checked": boundary_terms,
        "slope_height_and_real_bound_checks": slope_checks,
        "word_offset_record_sha256": digest.hexdigest(),
    }


def actual_prefixes():
    records = []
    total = 0
    for r in range(1, 9):
        length = 2 * 3 ** r + 1
        c = 29 if r % 2 else 13
        q = 3 ** (length + 2)
        assert (q + c) % 64 == 0
        start = (q + c) // 64
        original = (1 << length) - 1
        assert 32 * start < q
        assert (1 << (length - 1)) < original
        assert 27 < 32

        # Each tested horizon is <=L, so 2**t<3**(L+2) holds exactly.
        horizon = min(length, 256)
        state = start
        word = []
        s = 0
        beta = 0
        for position in range(horizon):
            bit = state & 1
            word.append(bit)
            if bit:
                beta = 3 * beta + (1 << position)
                s += 1
                state = (3 * state + 1) // 2
            else:
                state //= 2
            t = position + 1
            assert 3 ** s * start + beta == (1 << t) * state
            assert beta <= 3 ** t - 2 ** t

            # Multiply Q=q+c-64g by its odd denominator 3**s.
            numerator = (q + c) * 3 ** s + 64 * beta
            assert numerator == 64 * (1 << t) * state
            assert v2(numerator) == t + 6 + v2(state)
            assert v2(numerator) >= t + 6
            assert v2(q) == 0

            from_runs, slopes, spans = boundary_offset(word)
            assert from_runs == Fraction(-beta, 3 ** s)
            assert len(spans) == sum(
                value == 1 and (j == 0 or word[j - 1] == 0)
                for j, value in enumerate(word)
            )
            for slope in slopes:
                assert slope <= (1 << t) < q
                assert max(slope.numerator, slope.denominator) <= 3 ** t
            total += 1
        records.append(
            {
                "r": r,
                "L": length,
                "checked_prefixes": horizon,
                "odd_bits_at_test_horizon": sum(word),
                "odd_runs_at_test_horizon": len(run_boundaries(word)),
            }
        )
    return {"prefix_checks": total, "records": records}


def valuation_boundary_example():
    count = 0
    for k in range(2, 129):
        start = 1 << k
        time = k // 2
        state = start
        for _ in range(time):
            assert state % 2 == 0
            state //= 2
        assert state * state >= start
        remainder = (1 << time) * state
        assert remainder == start
        assert v2(remainder) - v2(start) == 0
        count += 1
    return {
        "power_of_two_sources_checked": count,
        "meaning": "The relative valuation gain is zero; no theorem violation.",
    }


def main():
    root = Path(__file__).resolve().parent
    receipt = {
        "status": "passed",
        "scope": (
            "Exact finite affine/run-boundary and actual-integer controls. "
            "The asymptotic theorem depends on its written proof and the "
            "classical Subspace Theorem, not these finite tests."
        ),
        "exhaustive_words": exhaustive_words(),
        "actual_prefixes": actual_prefixes(),
        "relative_valuation_boundary": valuation_boundary_example(),
        "source_sha256": {
            name: sha256(((root.parents[3] / "research_report/sections" / name) if name.endswith(".tex") else (root / name)).read_bytes()).hexdigest()
            for name in [
                "verify_sparse_runs.py",
                "NEXT_INTERFACE.md",
                "paper173_sparse_runs.tex",
                "SOURCES.md",
            ]
        },
    }
    destination = root / "sparse_runs_receipt.json"
    destination.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(
        json.dumps(
            {
                "status": receipt["status"],
                "binary_words": receipt["exhaustive_words"][
                    "all_binary_words_including_empty"
                ],
                "actual_prefixes": receipt["actual_prefixes"]["prefix_checks"],
                "relative_valuation_controls": receipt[
                    "relative_valuation_boundary"
                ]["power_of_two_sources_checked"],
                "receipt": str(destination),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
