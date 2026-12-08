#!/usr/bin/env python3
"""Independent normalized-source checks for the arithmetic review."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = Counter()


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def v2(value):
    value = abs(value)
    if not value:
        raise ValueError("zero has no finite valuation")
    return (value & -value).bit_length() - 1


def normalized_source(parameter, bits):
    # Direct (3^(L_j+2)-3^165)/2^59, without z_j or its common +13.
    modulus = 1 << (bits + 59)
    r = 4 + (1 << 54) * parameter
    exponent = (2 * pow(3, r, 1 << (bits + 56)) + 3) % (1 << (bits + 57))
    difference = (pow(3, exponent, modulus) - pow(3, 165, modulus)) % modulus
    if difference % (1 << 59):
        raise AssertionError("direct source normalization")
    return difference >> 59


def normalized_cylinder(parameter, depth, value, bits):
    modulus = 1 << (depth + bits)
    numerator = (normalized_source(parameter + (1 << depth) * value, depth + bits)
                 - normalized_source(parameter, depth + bits)) % modulus
    if numerator % (1 << depth):
        raise AssertionError("cylinder normalization")
    return numerator >> depth


def main():
    parameters = (0, 1, 11, 65539)
    depths = (0, 1, 13, 55, 56, 110)
    arguments = (2, 3, 4, 8, 17, 32)
    for parameter in parameters:
        for depth in depths:
            check(normalized_cylinder(parameter, depth, 1, 55) == 23644743928389883,
                  "independent_common_slope")
            for value in arguments:
                expected = depth + 56 + v2(comb(value, 2))
                modulus = 1 << (expected + 1)
                remainder = (normalized_cylinder(parameter, depth, value, expected + 1)
                             - value * normalized_cylinder(parameter, depth, 1, expected + 1)) % modulus
                check(remainder == 1 << expected, "independent_exact_curvature_next_bit")
    for depth in depths:
        modulus = 1 << (depth + 56)
        difference = (normalized_cylinder(0, depth + 1, 1, depth + 56)
                      - normalized_cylinder(0, depth, 1, depth + 56)) % modulus
        check(difference == 1 << (depth + 55), "independent_adjacent_slope_valuation")
    check(normalized_source(1, 14) == 8443, "independent_short_word_slope_constant")
    dependencies = [
        HERE / "ARITHMETIC_REVIEW.md",
        HERE / "verify_arithmetic_review.py",
        HERE.parent / "arithmetic/SOURCE_CURVATURE_AND_EXACT_LIFTS.md",
        HERE.parent / "arithmetic/report_fragment.tex",
        HERE.parent / "arithmetic/verify_source_lifts.py",
        HERE.parent / "arithmetic/validation.json",
    ]
    receipt = {
        "status": "passed", "date": "2026-12-08",
        "reviewer": "independent internal dynamics researcher",
        "assertions": sum(COUNTS.values()), "categories": dict(sorted(COUNTS.items())),
        "parameters": list(parameters), "depths": list(depths), "arguments": list(arguments),
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in dependencies},
        "scope": [
            "Proof and complete checker code reviewed; no mathematical or checker defect found.",
            "Source normalization is independently evaluated after canceling the common +13.",
            "Review checks are separate from primary component assertion totals.",
            "No full nonbase source, historical suite, Lean replay or external peer review.",
            "No prescribed-source weight bound or first-overweight high-bit forcing is proved."]}
    (HERE / "arithmetic_review.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": receipt["assertions"],
                      "categories": receipt["categories"], "sha256": receipt["sha256"]}, indent=2))


if __name__ == "__main__":
    main()
