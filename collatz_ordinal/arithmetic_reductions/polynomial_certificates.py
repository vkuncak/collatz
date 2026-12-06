#!/usr/bin/env python3
"""Exact checks for two-phase margins and checkpoint ternary-depth bounds.

This script prints JSON and does not write files.  The universal proofs are
in POLYNOMIAL.md; finite checks and finite first-hit dependencies are scoped
explicitly in the output.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import json


def valuation(n: int, prime: int) -> int:
    if n <= 0 or prime < 2:
        raise ValueError("valuation requires positive n and prime >= 2")
    result = 0
    while n % prime == 0:
        n //= prime
        result += 1
    return result


def shortcut(n: int) -> int:
    return (3 * n + 1) // 2 if n & 1 else n // 2


def full_phase(n: int) -> tuple[int, int, int]:
    """Directly execute a maximal odd/even phase from a positive odd n."""
    if n <= 0 or n % 2 == 0:
        raise ValueError("a full phase starts at a positive odd integer")
    odd = even = 0
    while n & 1:
        n = (3 * n + 1) // 2
        odd += 1
    while not n & 1:
        n //= 2
        even += 1
    return n, odd, even


def two_phase_source(
    endpoint: int, a: int, b: int, c: int, d: int
) -> tuple[int, int, int, int] | None:
    """Return (source, middle, first cofactor, second cofactor), or None."""
    if endpoint <= 0 or endpoint % 2 == 0 or min(a, b, c, d) < 1:
        raise ValueError("positive phase lengths and a positive odd endpoint required")
    numerator = (endpoint << d) + 1
    power = 3**c
    if numerator % power:
        return None
    second = numerator // power
    middle = (second << c) - 1
    numerator = (middle << b) + 1
    power = 3**a
    if numerator % power:
        return None
    first = numerator // power
    source = (first << a) - 1
    assert min(first, second, source, middle) > 0
    assert first % 2 == second % 2 == source % 2 == middle % 2 == 1
    return source, middle, first, second


def source_margin(
    original: int, endpoint: int, a: int, b: int, c: int, d: int
) -> int:
    """Return 3^(a+c)*(original-source), when the inverse is integral."""
    j = (endpoint << (b + c + d)) + (1 << (b + c)) - 3**c * ((1 << b) - 1)
    return 3 ** (a + c) * (original + 1) - (j << a)


def checkpoint_odd_lower_bound(original: int, p: int, strengthened: bool = True) -> int:
    """Necessary odd count for any smaller merger into the p-th odd checkpoint."""
    if original <= 1 or not original & 1 or not 1 <= p <= valuation(original + 1, 2):
        raise ValueError("the original must have at least p initial odd steps")
    s = valuation(original - 1, 3)
    return p + s + (17 if strengthened and s >= 66 else 1)


def check_two_phase_formulas() -> dict:
    tested = accepted = comparisons = checkpoint_margins = 0
    for endpoint in range(3, 256, 2):
        for a in range(1, 5):
            for b in range(1, 6):
                for c in range(1, 5):
                    for d in range(1, 6):
                        tested += 1
                        data = two_phase_source(endpoint, a, b, c, d)
                        j = ((endpoint << (b + c + d)) + (1 << (b + c))
                             - 3**c * ((1 << b) - 1))
                        denominator = 3 ** (a + c)
                        assert (data is not None) == (j % denominator == 0)
                        if data is None:
                            continue
                        accepted += 1
                        source, middle, first, second = data
                        assert source + 1 == (j << a) // denominator
                        assert full_phase(source) == (middle, a, b)
                        assert full_phase(middle) == (endpoint, c, d)
                        for original in (1, source, source + 1, 2 * source + 1):
                            margin = source_margin(original, endpoint, a, b, c, d)
                            assert margin == denominator * (original - source)
                            assert (source < original) == (margin >= denominator)
                            comparisons += 1
    # Independent substitution into the cleared polynomial identity, including
    # parameter combinations that are not integer-admissible inverses.
    for original in range(3, 128, 2):
        for p in range(valuation(original + 1, 2) + 1):
            endpoint = 3**p * (original + 1) // 2**p - 1
            for a, b, c, d in ((1, 1, 1, 1), (2, 1, 3, 2), (3, 4, 2, 5), (5, 2, 4, 3)):
                s, k = a + c, a + b + c + d
                coefficient = 2**p * 3**s - 2**k * 3**p
                constant = 2 ** (p + a) * (
                    2 ** (b + c) * (2**d - 1) + 3**c * (2**b - 1)
                )
                assert constant > 0 and coefficient != 0
                assert 2**p * source_margin(original, endpoint, a, b, c, d) == (
                    coefficient * (original + 1) + constant
                )
                checkpoint_margins += 1
    return {
        "endpoint_range": [3, 255],
        "endpoint_parity": "odd",
        "odd_run_ranges": [1, 4],
        "even_run_ranges": [1, 5],
        "parameter_tuples": tested,
        "integral_two_phase_sources": accepted,
        "source_comparisons": comparisons,
        "checkpoint_polynomial_identity_checks": checkpoint_margins,
    }


def check_checkpoint_bound() -> dict:
    """Check genuine finite trajectories, without assuming an inverse template."""
    targets: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    for original in range(3, 512, 2):
        endpoint = original
        for p in range(1, valuation(original + 1, 2) + 1):
            assert endpoint & 1
            endpoint = shortcut(endpoint)
            targets[endpoint].append((original, p, valuation(original - 1, 3)))
    hits = tight = checked_steps = 0
    examples = []
    max_steps = 0
    for source in range(1, 511):
        endpoint, steps, odds = source, 0, 0
        while endpoint != 1:
            odds += endpoint & 1
            endpoint = shortcut(endpoint)
            steps += 1
            checked_steps += 1
            assert steps <= 256, "finite check exceeded its explicit trajectory cap"
            for original, p, s in targets.get(endpoint, []):
                if source >= original:
                    continue
                hits += 1
                assert odds >= p + s + 1
                if odds == p + s + 1:
                    tight += 1
                    if len(examples) < 8:
                        examples.append({"source": source, "original": original,
                                         "p": p, "odd_count": odds, "steps": steps})
        max_steps = max(max_steps, steps)
    assert hits > 0 and tight > 0
    return {
        "odd_original_range": [3, 511],
        "source_range": [1, 510],
        "all_initial_odd_checkpoints_including_even_exit": True,
        "trajectory_step_cap": 256,
        "largest_observed_first_hit_length": max_steps,
        "checked_shortcut_steps": checked_steps,
        "smaller_merger_hits": hits,
        "hits_attaining_basic_lower_bound": tight,
        "tight_examples": examples,
    }


def auxiliary_certificates(r: int = 16) -> dict:
    c = Fraction(3, 2) ** r
    bound = (2 * c.numerator - 1) // c.denominator
    records = []
    minimum: Fraction | None = None
    maxim = 0
    witnesses = []
    for start in range(1, bound + 1):
        n = start
        bits = []
        while n != 1:
            bit = n & 1
            bits.append(str(bit))
            n = shortcut(n)
            assert len(bits) <= 10000, "auxiliary first-hit construction exceeded its cap"
        word = "".join(bits)
        odd = word.count("1")
        beta = count = 0
        for position, bit in enumerate(word):
            if bit == "1":
                beta = 3 * beta + 2**position
                count += 1
        assert count == odd
        assert 3**odd * start + beta == 2 ** len(word)
        value = Fraction(2) ** (len(word) - 2 * odd)
        record = {"start": start, "shortcut_length": len(word),
                  "odd_count": odd, "word": word}
        records.append(record)
        maxim = max(maxim, odd)
        if minimum is None or value < minimum:
            minimum, witnesses = value, [start]
        elif value == minimum:
            witnesses.append(start)
    assert minimum is not None
    threshold = max(1, maxim)
    correction = max(c - 2, Fraction(0)) / 2
    while minimum * 4**threshold <= c * 3**threshold + correction:
        threshold += 1
    left = minimum * 4**threshold
    right = c * 3**threshold + correction
    assert left > right
    if r == 16:
        assert (bound, maxim, minimum, threshold) == (1313, 66, Fraction(1, 131072), 66)
        assert witnesses == [871, 1161]
    canonical = json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    return {
        "R": r,
        "c": [c.numerator, c.denominator],
        "auxiliary_input_bound": bound,
        "checked_first_hit_paths": len(records),
        "maximum_odd_count": maxim,
        "mu": [minimum.numerator, minimum.denominator],
        "minimum_attainers": [record for record in records if record["start"] in witnesses],
        "S_threshold": threshold,
        "inequality_left": [left.numerator, left.denominator],
        "inequality_right": [right.numerator, right.denominator],
        "inequality_margin": [(left - right).numerator, (left - right).denominator],
        "canonical_auxiliary_records_sha256": hashlib.sha256(canonical).hexdigest(),
        "auxiliary_records": records,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--include-auxiliary", action="store_true",
                        help="include all checked finite first-hit words in the JSON")
    args = parser.parse_args()
    auxiliary = auxiliary_certificates()
    if not args.include_auxiliary:
        auxiliary.pop("auxiliary_records")
    result = {
        "status": "passed",
        "scope": "Exact finite checks and explicit finite dependencies; universal statements use POLYNOMIAL.md proofs.",
        "two_phase_formulas": check_two_phase_formulas(),
        "checkpoint_bound": check_checkpoint_bound(),
        "finite_strengthening": auxiliary,
        "universal_coverage_claimed": False,
        "new_lean_proof_claimed": False,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
