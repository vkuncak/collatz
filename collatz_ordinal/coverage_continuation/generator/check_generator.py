#!/usr/bin/env python3
"""Exact checks for finite G levels and the integral inverse-word bound.

Standard library only.  No Collatz conjecture, floating-point test, or
trajectory-search cutoff is used by any theorem check.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path


@lru_cache(None)
def generator(b: int) -> Fraction:
    assert b > 0 and b % 3
    if b == 1:
        return Fraction(1)
    if b % 2 == 0:
        return 2 * generator(b // 2)
    return (2 * generator((b + 3) // 2) - 1) / 3


def collatz(x: Fraction) -> Fraction:
    assert x.denominator % 2
    return (3 * x + 1) / 2 if x.numerator % 2 else x / 2


def h_depth(b: int) -> int:
    h = 0
    while b != 1:
        b = (b + 3) // 2 if b % 2 else b // 2
        h += 1
    return h


def depth_formula(b: int) -> int:
    h = (b - 1).bit_length()
    return h if pow(2, h, 3) == b % 3 else h + 1


def reduced_ternary_exponent(x: Fraction) -> int:
    denominator = x.denominator
    m = 0
    while denominator % 3 == 0:
        denominator //= 3
        m += 1
    assert denominator == 1
    return m


def affine_word(word: int, length: int) -> tuple[int, int]:
    """Return (odd count, offset) for chronological low-bit-first word."""
    s, offset = 0, 0
    for j in range(length):
        if word >> j & 1:
            s += 1
            offset = 3 * offset + (1 << j)
    return s, offset


def residue_table_by_congruences(length: int) -> list[int]:
    """Independent construction: one exact congruence for each parity word."""
    counts = [0] * (3**length)
    for word in range(1 << length):
        s, offset = affine_word(word, length)
        modulus = 3**s
        residue = 0 if s == 0 else offset * pow(1 << length, -1, modulus) % modulus
        for x in range(residue, len(counts), modulus):
            counts[x] += 1
    return counts


def direct_fraction_preimages(y: int, length: int) -> list[Fraction]:
    values = [Fraction(y)]
    for _ in range(length):
        values = [z for x in values for z in (2 * x, (2 * x - 1) / 3)]
    return values


def cutoff_bound(b: int, maxima: list[int]) -> int:
    k = (b - 1).bit_length()
    q, r = divmod(k, 8)
    return 2 + 62 * ((26**q - 1) // 25) + 26**q * sum(maxima[:r])


def sharper_cutoff_bound(b: int, maxima: list[int]) -> int:
    k = (b - 1).bit_length()
    length = max(k - 1, 0)
    q, r = divmod(length, 8)
    return 2 + 62 * ((26**q - 1) // 25) + 26**q * sum(maxima[:r])


def main() -> None:
    out = Path(__file__).resolve().parent
    tables = [[1]]
    table_records = []
    direct_cases = 0
    for r in range(9):
        if r:
            prev = tables[-1]
            modulus = len(prev)
            table = [
                prev[(2 * x) % modulus]
                + (prev[((2 * x - 1) // 3) % modulus] if x % 3 == 2 else 0)
                for x in range(3 * modulus)
            ]
            tables.append(table)
        table = tables[r]
        assert table == residue_table_by_congruences(r)
        assert sum(table) == 4**r
        maximum = max(table)
        witnesses = [x for x, value in enumerate(table) if value == maximum]
        for y in range(1, 65):
            rational_values = direct_fraction_preimages(y, r)
            integer_values = [x for x in rational_values if x.denominator == 1]
            assert len(integer_values) == table[y % len(table)]
            assert all(x > 0 for x in integer_values)
            assert len(set(integer_values)) == len(integer_values)
            for n in integer_values:
                x = n
                for _ in range(r):
                    x = collatz(x)
                assert x == y
            direct_cases += 1
        packed = json.dumps(table, separators=(",", ":")).encode()
        table_records.append({
            "length": r,
            "modulus": len(table),
            "sum": sum(table),
            "maximum": maximum,
            "maximizing_residues": witnesses,
            "counts_sha256": sha256(packed).hexdigest(),
            "histogram": dict(sorted(Counter(table).items())),
        })
    maxima = [record["maximum"] for record in table_records]
    assert maxima == [1, 2, 3, 5, 7, 10, 14, 20, 26]
    for i in range(9):
        for j in range(9 - i):
            assert maxima[i + j] <= maxima[i] * maxima[j]
    for r in range(8):
        # Exact finite comparisons used for the convenient constant 6.
        assert (25 * sum(maxima[:r]) + 62) ** 8 < 75**8 * 26**r

    level_records = []
    integral_inverse_level = {4}
    for h in range(15):
        indices = [1] if h == 0 else [2] if h == 1 else [
            (1 << h) - 3 * p for p in range(1 << (h - 2))
        ]
        integer_values = set()
        positive_count = 0
        for b in indices:
            assert h_depth(b) == depth_formula(b) == h
            value = generator(b)
            assert value <= b and value != 0
            positive_count += value > 0
            s, offset = affine_word(((1 << h) - b) // 3, h)
            assert value == Fraction((1 << h) - offset, 3**s)
            assert (value.denominator == 1) == (((1 << h) - offset) % (3**s) == 0)
            assert (value > 0) == (offset < 1 << h)
            x, parity_integer, odd_count = value, 0, 0
            for j in range(h):
                assert x != 1, (b, h, j)
                bit = x.numerator % 2
                parity_integer += bit << j
                odd_count += bit
                x = collatz(x)
            assert x == 1
            assert b == (1 << h) - 3 * parity_integer
            assert odd_count == s
            if value.denominator == 1:
                assert value > 0
                n = value.numerator
                assert h == (b - 1).bit_length()
                integer_values.add(n)
                if h >= 2:
                    assert 4 * b > 3**s * n
                    assert 3**s * b <= 10**s * n
                if h >= 3:
                    assert parity_integer < (1 << (h - 3))
                    assert b > 5 * (1 << (h - 3))
            for inverse_value, odd in ((2 * value, False), ((2 * value - 1) / 3, True)):
                m = reduced_ternary_exponent(value)
                m_next = reduced_ternary_exponent(inverse_value)
                if m:
                    assert m_next == m + int(odd)
                elif odd:
                    assert (m_next == 0) == (value.numerator % 3 == 2)
                else:
                    assert m_next == 0
        if h >= 2:
            assert integer_values == integral_inverse_level
            if h - 2 <= 8:
                assert len(integer_values) == tables[h - 2][4 % (3 ** (h - 2))]
            integral_inverse_level = {2 * y for y in integral_inverse_level} | {
                (2 * y - 1) // 3 for y in integral_inverse_level if y % 3 == 2
            }
        level_records.append({
            "depth": h,
            "index_count": len(indices),
            "positive_rational_count": positive_count,
            "negative_rational_count": len(indices) - positive_count,
            "integer_count": len(integer_values),
        })

    index_limit = 1 << 14
    checked_indices = 0
    integer_prefix_count = 0
    for b in range(1, index_limit + 1):
        if b % 3:
            checked_indices += 1
            assert h_depth(b) == depth_formula(b)
            integer_prefix_count += generator(b).denominator == 1
        assert integer_prefix_count <= cutoff_bound(b, maxima)
        assert integer_prefix_count <= sharper_cutoff_bound(b, maxima)

    certificate = {
        "schema": "collatz-g-integral-residue-table-v1",
        "length": 8,
        "modulus": 3**8,
        "definition": "F_r(y) counts integral length-r inverse words ending at positive integer y",
        "counts": tables[8],
        "maximum": 26,
        "maximizing_residues": table_records[8]["maximizing_residues"],
    }
    certificate_bytes = (json.dumps(certificate, separators=(",", ":")) + "\n").encode()
    (out / "residue_certificate.json").write_bytes(certificate_bytes)
    receipt = {
        "schema": "collatz-g-level-checks-v1",
        "status": "all_exact_checks_passed",
        "arithmetic": "Python unbounded integers and fractions.Fraction",
        "scope": "finite verification of the accompanying unconditional proofs; no image-coverage proof",
        "maximum_residue_length": 8,
        "independently_equal_residue_entries": sum(len(t) for t in tables),
        "direct_fraction_preimage_cases": direct_cases,
        "index_limit": index_limit,
        "indices_checked": checked_indices,
        "integer_outputs_within_index_limit": integer_prefix_count,
        "complete_levels_checked_through": 14,
        "integer_outputs_have_exact_ceiling_log_depth": True,
        "mandatory_final_three_even_steps_checked": True,
        "both_coarse_and_sharper_cutoff_bounds_checked": True,
        "level_records": level_records,
        "residue_table_records": table_records,
        "certificate_sha256": sha256(certificate_bytes).hexdigest(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "status": receipt["status"],
        "residue_entries": receipt["independently_equal_residue_entries"],
        "direct_fraction_cases": direct_cases,
        "indices_checked": checked_indices,
        "maxima": maxima,
        "integer_level_counts": [r["integer_count"] for r in level_records],
        "integer_outputs_within_index_limit": integer_prefix_count,
    }, indent=2))


if __name__ == "__main__":
    main()
