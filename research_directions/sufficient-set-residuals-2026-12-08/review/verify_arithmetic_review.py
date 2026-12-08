#!/usr/bin/env python3
"""Independent forward-affine controls for the residual inverse proof."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ARITH = HERE.parent / "arithmetic"
COUNTS = Counter()
PREFIX = "OEOOOEEEOEOEOOEEEOE"


def check(condition, category, label):
    if not condition:
        raise AssertionError(f"{category}: {label}")
    COUNTS[category] += 1


def forward_word(inverse_word):
    return "".join("1" if letter == "O" else "0" for letter in reversed(inverse_word))


def forward_affine(word):
    coefficient, constant, denominator = 1, 0, 1
    for bit in word:
        if bit == "1":
            constant = 3 * constant + denominator
            coefficient *= 3
        denominator *= 2
    return coefficient, constant, denominator


def forward_progression(base, step, word, label):
    for i, bit in enumerate(word):
        check(base > 0 and base % 2 == int(bit) and step % 2 == 0,
              "independent_whole_progression_forward_guards", f"{label}, step {i}")
        if bit == "1":
            base, step = (3 * base + 1) // 2, 3 * step // 2
        else:
            base, step = base // 2, step // 2
    return base, step


def actual_forward(source, length):
    word = ""
    for _ in range(length):
        word += str(source % 2)
        source = (3 * source + 1) // 2 if source % 2 else source // 2
    return source, word


def parameters_from_forward(r):
    word = forward_word(PREFIX + "O" * r)
    coefficient, constant, denominator = forward_affine(word)
    # To make the inverse endpoint 20 mod 27, solve
    # denominator*(20 + 3^12*t) - constant = 20*coefficient mod 27*coefficient.
    rhs = 20 * coefficient + constant - 20 * denominator
    assert rhs % (3**12) == 0
    modulus = 3**r
    t = (rhs // 3**12) * pow(denominator, -1, modulus) % modulus
    x = 20 + 3**12 * t
    numerator = denominator * x - constant
    assert numerator % coefficient == 0
    y = numerator // coefficient
    return word, coefficient, constant, denominator, t, x, y


def prefix_and_run_controls():
    category = "independent_forward_affine_reconstruction"
    a, c, d = forward_affine(forward_word(PREFIX))
    check((a, c, d) == (3**9, 1470946, 2**19), category, "fixed prefix")
    check(actual_forward(458, 19) == (20, forward_word(PREFIX)),
          category, "base prefix in forward orientation")
    for r in (8, 9, 10, 17, 31, 64):
        word, a, c, d, t, x, y = parameters_from_forward(r)
        check(a == 3 ** (r + 9) and c == 1451263 * 2**r + a and d == 2 ** (r + 19),
              category, f"complete run r={r}")
        expected_t = (7 * 3 ** (r - 2) * pow(2, -r, 3**r) - 17) * pow(2, -19, 3**r) % (3**r)
        check(t == expected_t, "independent_forward_source_congruence", f"r={r}")
        check(y % 27 == 20 and x % (3**12) == 20 and y > 0,
              "independent_same_set_and_size", f"membership r={r}")
        got = forward_progression(y, 27 * d, word, f"r={r}")
        check(got == (x, 3 ** (r + 12)),
              "independent_whole_progression_endpoints", f"r={r}")
        check((y < x and 27 * d < 3 ** (r + 12)) if r >= 9 else (y > x and d > a),
              "independent_same_set_and_size", f"strict size boundary r={r}")
        if r == 8:
            check((t, x, y) == (383, 203541923, 211544831),
                  "independent_printed_boundary_controls", "failed lower run threshold")
        if r == 9:
            check((t, x, y, 3**21, 27 * d)
                  == (14234, 7564531214, 5241303551, 10460353203, 7247757312),
                  "independent_printed_boundary_controls", "first successful family")
    check(2**28 < 3**18 and Fraction(2**29, 3**19) == Fraction(2**28, 3**18) * Fraction(2, 3),
          category, "uniform slope base and multiplier")


def intersection_controls():
    category = "independent_source_coordinate_crt"
    for r, h in ((9, 1), (9, 15), (10, 3), (17, 53)):
        word, a, c, d, _, x0, _ = parameters_from_forward(r)
        ternary = 3 ** (r + 12)
        binary = 64**h
        binary_residue = -65 * pow(17, -1, binary) % binary
        x = x0 + ternary * ((binary_residue - x0) * pow(ternary, -1, binary) % binary)
        y = (d * x - c) // a
        check(x % ternary == x0 and (17 * x + 65) % binary == 0
              and gcd(ternary, binary) == 1,
              category, f"exact CRT r={r},h={h}")
        check(actual_forward(x, 6 * h)[1] == "111100" * h,
              category, f"actual expanding prefix r={r},h={h}")
        check(actual_forward(y, len(word)) == (x, word) and 0 < y < x and y % 27 == 20,
              category, f"direct smaller-S certificate r={r},h={h}")
        check(forward_progression(y, 27 * d * binary, word, f"joint r={r},h={h}")
              == (x, ternary * binary),
              category, f"whole CRT progression r={r},h={h}")
        if (r, h) == (9, 1):
            check((x, y) == (624725370191, 432858984959),
                  category, "printed repeated-return example")

    for h in (1, 15, 53):
        modulus = 3**13
        binary = 64**h
        residue = -65 * pow(17, -1, binary) % binary
        x = 20 + modulus * ((residue - 20) * pow(modulus, -1, binary) % binary)
        t = (x - 20) // 3**12
        check(t % 3 == 0 and (17 + 2**19 * t) % 3 == 2
              and actual_forward(x, 6 * h)[1] == "111100" * h,
              "independent_exact_leftovers", f"h={h}")


def integrality_and_barrier_controls():
    category = "independent_integrality_invariant"
    for initial in (1, 4, 7):
        for tail in ("E" * 40, "O" * 40, "EO" * 20, PREFIX):
            value = Fraction(2 * initial - 1, 3)
            for letter in tail:
                value = 2 * value if letter == "E" else (2 * value - 1) / 3
            denominator = value.denominator
            while denominator % 3 == 0:
                denominator //= 3
            check(value.denominator > 1 and denominator == 1 and value.numerator % 3 != 0,
                  category, f"initial={initial},tail={tail}")

    # Whole direct-word progressions whose base endpoint lies in S.
    # Long even tails test the absence of any even-step restriction.
    inverse_words = ("E" * 18, "O" + "E" * 17, PREFIX + "E" * 16)
    for inverse_word in inverse_words:
        k = inverse_word.count("O")
        n = k + 3
        word = forward_word(inverse_word)
        a, c, d = forward_affine(word)
        base = Fraction(20 * d - c, a)
        check(base.denominator == 1 and base.numerator >= 20 and base.numerator % 27 == 20
              and d >= a and c >= 0,
              "independent_odd_depth_barrier", f"base word {inverse_word}")
        for t in (1, 7, 19):
            x = 20 + 3**n * t
            y = Fraction(d * x - c, a)
            check(y.denominator == 1 and y.numerator % 27 == 20 and y >= x
                  and y - x == (Fraction(d, a) - 1) * (x - 20) + base - 20,
                  "independent_odd_depth_barrier", f"whole-family decomposition t={t},k={k}")

    for n, v in ((3, 1), (12, 7), (20, 1)):
        x, y = 20 + 256 * 3**n * v, 20 + 192 * 3**n * v
        check(0 < y < x and x % 27 == y % 27 == 20
              and actual_forward(x, 8) == (1 + 9 * 3**n * v, "00100010")
              and actual_forward(y, 6) == (1 + 9 * 3**n * v, "001000")
              and x % 64 != 15,
              "independent_two_arm_scope_control", f"N={n},v={v}")


def main():
    prefix_and_run_controls()
    intersection_controls()
    integrality_and_barrier_controls()
    canonical = json.loads((ARITH / "validation.json").read_text())
    check(canonical["status"] == "passed" and canonical["assertions"] == 1266,
          "reviewed_canonical_receipt_without_replay", "recorded primary count")
    for relative, digest in canonical["sha256"].items():
        check(sha256((ROOT / relative).read_bytes()).hexdigest() == digest,
              "reviewed_canonical_receipt_without_replay", relative)
    controls = {"status": "passed", "assertions": sum(COUNTS.values()),
                "categories": dict(sorted(COUNTS.items())),
                "canonical_primary_assertions_not_replayed": 1266}
    (HERE / "arithmetic_controls.json").write_text(json.dumps(controls, indent=2) + "\n")
    inputs = [ARITH / "RESIDUAL_INVERSE_FAMILY.md", ARITH / "verify_residual_inverse.py",
              ARITH / "report_fragment.tex", ARITH / "validation.json",
              HERE / "ARITHMETIC_REVIEW.md", Path(__file__).resolve(), HERE / "arithmetic_controls.json"]
    receipt = {"status": "accepted_with_stated_hypotheses",
               "independent_assertions": controls["assertions"],
               "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in inputs}}
    (HERE / "arithmetic_review.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "independent_assertions": controls["assertions"],
                      "bindings": len(inputs)}, indent=2))


if __name__ == "__main__":
    main()
