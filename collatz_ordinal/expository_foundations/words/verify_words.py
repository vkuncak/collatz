#!/usr/bin/env python3
"""Exact controls for the word background; not a replacement for its proofs."""

from __future__ import annotations

import hashlib
import json
import math
import re
from fractions import Fraction
from itertools import product
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SECTIONS = ROOT / "research_report" / "sections"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def floor(value: Fraction) -> int:
    return value.numerator // value.denominator


def ceil(value: Fraction) -> int:
    return -floor(-value)


def mechanical(alpha: Fraction, rho: Fraction, length: int,
               upper: bool = False) -> tuple[int, ...]:
    rounded = ceil if upper else floor
    values = [rounded(j * alpha + rho) for j in range(length + 1)]
    return tuple(b - a for a, b in zip(values, values[1:]))


def eventual(prefix: str, period: str, length: int) -> str:
    assert period
    return (prefix + period * ((length + len(period)) // len(period)))[:length]


def all_factors(prefix: str, period: str, n: int) -> set[str]:
    if n == 0:
        return {""}
    word = eventual(prefix, period, len(prefix) + len(period) + n)
    return {word[i:i + n] for i in range(len(prefix) + len(period))}


def primitive_root(word: str) -> str:
    assert word
    for length in range(1, len(word) + 1):
        if len(word) % length == 0 and word == word[:length] * (len(word) // length):
            return word[:length]
    raise AssertionError


def binary_words(maximum: int, allow_empty: bool) -> list[str]:
    return ["".join(bits) for n in range(0 if allow_empty else 1, maximum + 1)
            for bits in product("01", repeat=n)]


def valuation(value: int) -> int:
    assert value
    value = abs(value)
    return (value & -value).bit_length() - 1


def product_value(z: int, precision: int) -> int:
    modulus = 1 << precision
    result = 1
    while z:
        result = result * (1 - z) % modulus
        z = z * z % modulus
    return result


def main() -> None:
    # All factors of UV^infinity occur at one of |U|+|V| starting
    # positions. Thus the following finite tests use exact global
    # factor sets of their stated eventually periodic examples.
    morse_controls = 0
    for prefix in binary_words(3, True):
        for period in binary_words(4, False):
            budget = len(prefix) + len(period)
            complexity = [len(all_factors(prefix, period, n)) for n in range(budget + 1)]
            n = next(n for n in range(1, budget + 1) if complexity[n] <= n)
            k = next(k for k in range(n) if complexity[k] == complexity[k + 1])
            if k == 0:
                assert complexity[1] == 1
            else:
                sample = eventual(prefix, period, budget + k + 1)
                successors: dict[str, str] = {}
                for i in range(budget):
                    state, successor = sample[i:i + k], sample[i + 1:i + k + 1]
                    if state in successors:
                        assert successors[state] == successor
                    successors[state] = successor
                seen: dict[str, int] = {}
                state = sample[:k]
                while state not in seen:
                    seen[state] = len(seen)
                    state = successors[state]
                start, end = seen[state], len(seen)
                assert end <= complexity[k] <= n
                derived_prefix = sample[:start]
                derived_period = sample[start:end]
                # Beyond both preperiods, one common multiple of the
                # periods decides equality of these periodic tails.
                cap = max(start, len(prefix)) + math.lcm(len(derived_period), len(period))
                assert eventual(prefix, period, cap) == eventual(derived_prefix, derived_period, cap)
            morse_controls += 1

    rational_mechanical_controls = 0
    intercepts = [Fraction(0), Fraction(1, 2), Fraction(-1, 3), Fraction(4, 3)]
    for denominator in range(1, 10):
        for numerator in range(denominator + 1):
            alpha = Fraction(numerator, denominator)
            for rho in intercepts:
                for upper in [False, True]:
                    bits = mechanical(alpha, rho, 112, upper)
                    assert set(bits) <= {0, 1}
                    assert bits[denominator:] == bits[:-denominator]
                    count = 0
                    for n, bit in enumerate(bits, start=1):
                        count += bit
                        assert abs(count - n * alpha) < 1
                    for n in range(1, 17):
                        factors = {bits[i:i + n] for i in range(denominator)}
                        assert len(factors) <= n + 1
                        assert {sum(factor) for factor in factors} <= {floor(n * alpha), ceil(n * alpha)}
                    if upper:
                        complement = mechanical(1 - alpha, -rho, len(bits), False)
                        assert bits == tuple(1 - bit for bit in complement)
                    rational_mechanical_controls += 1
    assert mechanical(Fraction(2, 5), Fraction(0), 10) == tuple(map(int, "0010100101"))
    assert mechanical(Fraction(2, 5), Fraction(0), 10, True) == tuple(map(int, "1010010100"))

    # Exact quadratic-irrational example alpha=sqrt(2)-1, rho=0.
    # floor(k*alpha)=isqrt(2*k*k)-k requires no floating arithmetic.
    length = 4096
    lower_counts = [math.isqrt(2 * k * k) - k for k in range(length + 1)]
    upper_counts = [value + (k > 0) for k, value in enumerate(lower_counts)]
    irrational_complexities = []
    for counts in [lower_counts, upper_counts]:
        bits = tuple(b - a for a, b in zip(counts, counts[1:]))
        complexities = [len({bits[i:i + n] for i in range(length - n + 1)}) for n in range(1, 33)]
        assert complexities == list(range(2, 34))
        irrational_complexities.append(complexities)

    words = binary_words(5, False)
    commutation_controls = 0
    commuting_pairs = 0
    for u in words:
        for v in words:
            commutes = u + v == v + u
            assert commutes == (primitive_root(u) == primitive_root(v))
            commuting_pairs += commutes
            commutation_controls += 1

    # Independent definitions: substitution, digit parity, and expanded
    # finite-product coefficients agree through 2^12 symbols.
    tm = "0"
    coefficients = [1]
    for _ in range(12):
        tm = "".join("01" if bit == "0" else "10" for bit in tm)
        coefficients = coefficients + [-value for value in coefficients]
    digits = [n.bit_count() & 1 for n in range(1 << 12)]
    assert list(map(int, tm)) == digits
    assert coefficients == [1 - 2 * bit for bit in digits]
    for n in range(1 << 11):
        assert coefficients[2 * n] == coefficients[n]
        assert coefficients[2 * n + 1] == -coefficients[n]
    errors = [coefficients[0] - 1] + [c + 1 for c in coefficients[1:]]
    assert errors[:4] == [0, 0, 0, 2]
    assert set(errors) <= {0, 2}

    pade_controls = 0
    maximum_precision = 0
    for p in range(1, 9):
        for denominator in [1, 3, 5, 243]:
            for m in range(6):
                n = 1 << m
                expected = 3 * p * n + 1
                precision = expected + 8
                modulus = 1 << precision
                z = (1 << p) * pow(denominator, -1, modulus) % modulus
                exact = product_value(z, precision)
                power, initial = z, 1
                for _ in range(m):
                    initial = initial * (1 - power) % modulus
                    power = power * power % modulus
                approximation = initial * (1 - 2 * power) * pow(1 - power, -1, modulus) % modulus
                assert valuation((exact - approximation) % modulus) == expected
                maximum_precision = max(maximum_precision, precision)
                pade_controls += 1
    assert valuation(2 * 2**3 + 2**4) == 5

    # The tightened type [d-1/d] is checked from every frozen catalogue
    # entry, rather than inferred from the looser published degree bound.
    catalogue_path = ROOT / "collatz_ordinal" / "rational_tail_progress" / "pade" / "pade_catalogue.json"
    entries = json.loads(catalogue_path.read_text())["entries"]
    assert sorted(row["d"] for row in entries) == list(range(40, 81))
    for row in entries:
        d = row["d"]
        a, b = row["numerator_coefficients_low_first"], row["denominator_coefficients_low_first"]
        assert max(i for i, c in enumerate(a) if c) <= d - 1
        assert max(i for i, c in enumerate(b) if c) <= d
        assert a[0] == b[0] and b[0] & 1
        for k in range(2 * d + 1):
            error = sum(c * (1 - 2 * ((k - j).bit_count() & 1))
                        for j, c in enumerate(b) if j <= k)
            error -= a[k] if k < len(a) else 0
            assert (error == 0) if k < 2 * d else (valuation(error) == 1)

    # Every pre-existing equation/result label survives the report split.
    baseline = json.loads((HERE / "baseline_labels.json").read_text())
    owned = ["background_words.tex", "structured_word_obstruction.tex",
             "actual_parity.tex", "parity_gap.tex", "rational_tails.tex"]
    labels = []
    for name in owned:
        labels.extend(re.findall(r"\\label\{([^}]+)\}", (SECTIONS / name).read_text()))
    assert len(labels) == len(set(labels))
    old = [label for group in baseline["labels"].values() for label in group]
    assert all(label in labels for label in old)

    source_names = ["verify_words.py", "NOTES.md", "SOURCES.md", "references_additions.bib", "baseline_labels.json"]
    receipt = {
        "status": "passed",
        "scope": "Exact finite controls for explicitly proved background lemmas; no new Collatz claim.",
        "eventually_periodic_morse_hedlund_controls": morse_controls,
        "rational_mechanical_controls": rational_mechanical_controls,
        "rational_intercepts": list(map(str, intercepts)),
        "quadratic_irrational_example": {"slope": "sqrt(2)-1", "intercept": 0,
                                        "prefix_length": length, "factor_lengths": [1, 32],
                                        "lower_and_upper_complexities": irrational_complexities},
        "commutation_controls": commutation_controls,
        "commuting_pairs": commuting_pairs,
        "thue_morse_product_coefficients": len(coefficients),
        "exact_pade_error_controls": pade_controls,
        "maximum_padic_precision": maximum_precision,
        "catalogue_entries_with_type_d_minus_1_over_d": len(entries),
        "catalogue_sha256": sha(catalogue_path),
        "preserved_old_labels": {"baseline": baseline["baseline"], "count": len(old), "all_unique": True},
        "source_hashes": {name: sha(HERE / name) for name in source_names},
        "report_hashes": {name: sha(SECTIONS / name) for name in owned},
    }
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: receipt[key] for key in ["status", "eventually_periodic_morse_hedlund_controls",
                      "rational_mechanical_controls", "commutation_controls", "exact_pade_error_controls",
                      "catalogue_entries_with_type_d_minus_1_over_d", "preserved_old_labels"]}, sort_keys=True))


if __name__ == "__main__":
    main()
