#!/usr/bin/env python3
"""Finite exact controls for the written all-parameter source-filter proof."""

from itertools import combinations
from pathlib import Path
import hashlib
import json


def compositions(total, length):
    for cuts in combinations(range(1, total), length - 1):
        points = (0,) + cuts + (total,)
        yield tuple(points[j + 1] - points[j] for j in range(length))


def actual_valuations(value, length):
    values = []
    for _ in range(length):
        numerator = 3 * value + 1
        exponent = (numerator & -numerator).bit_length() - 1
        values.append(exponent)
        value = numerator >> exponent
    return tuple(values)


def offset_numerator(composition):
    value = total = 0
    for exponent in composition:
        value = 3 * value + (1 << total)
        total += exponent
    return value


def main():
    checks = passing = parameters = 0
    for source in range(1, 64, 2):
        for length in range(1, 6):
            true = actual_valuations(source, length)
            for total in range(length, 2 * length + 3):
                found = []
                for word in compositions(total, length):
                    offset = offset_numerator(word)
                    good = ((offset - (1 << total) + 3 ** length * source)
                            % (1 << (total + 1)) == 0)
                    assert good == (word == true)
                    if good:
                        found.append(word)
                    checks += 1
                assert len(found) == int(sum(true) == total)
                passing += len(found)
                parameters += 1

    # A terminal-integrality-only condition misses exactness of the last valuation.
    assert (3 * 1 + 1) % 2 == 0
    assert (3 * 1 + 1) % 4 != 2

    residual_checks = 0
    for r in range(1, 7):
        length = 2 * 3 ** r + 1
        c = 29 if r % 2 else 13
        checkpoint = (3 ** (length + 2) + c) // 64
        initial_even = (checkpoint & -checkpoint).bit_length() - 1
        source = checkpoint >> initial_even
        for odd_steps in range(1, 7):
            word = actual_valuations(source, odd_steps)
            total = sum(word)
            offset = offset_numerator(word)
            left = (1 << (initial_even + 6)) * offset
            right = ((1 << (total + initial_even + 6))
                     - 3 ** (length + 2 + odd_steps) - c * 3 ** odd_steps)
            assert (left - right) % (1 << (total + initial_even + 7)) == 0
            residual_checks += 1

    proof = Path(__file__).with_name("SOURCE_FILTER.md")
    receipt = {
        "status": "passed",
        "scope": "Finite exact controls for the independently proved source filter; no uniform residual descent assertion.",
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "composition_source_checks": checks,
        "parameter_cases": parameters,
        "passing_compositions": passing,
        "residual_formula_checks": residual_checks,
    }
    Path(__file__).with_name("source_filter_receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
