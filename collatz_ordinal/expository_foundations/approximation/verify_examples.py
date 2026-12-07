#!/usr/bin/env python3
"""Exact finite controls for the approximation exposition; no deep-theorem test."""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = "93b82bca7f1807dd99fbf640a0cddbb70168fb26"
OWNED_SECTIONS = (
    "arithmetic_reductions.tex",
    "arithmetic_approximation.tex",
    "arithmetic_supplement.tex",
    "approximation_audit.tex",
)


def valuation(n, prime):
    assert n != 0
    n = abs(n)
    exponent = 0
    while n % prime == 0:
        exponent += 1
        n //= prime
    return exponent


def evaluate(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * x + coefficient
    return value


def lift(coefficients, prime, precision):
    derivative = tuple(i * c for i, c in enumerate(coefficients))[1:]
    root, modulus = 1, prime
    residues = []
    for n in range(1, precision + 1):
        assert evaluate(coefficients, root) % modulus == 0
        assert evaluate(derivative, root) % prime != 0
        residues.append(root)
        if n < precision:
            digit = (
                -(evaluate(coefficients, root) // modulus)
                * pow(evaluate(derivative, root), -1, prime)
            ) % prime
            root += digit * modulus
            modulus *= prime
    return residues


def logarithm_interval(value, terms=60):
    """Integrate the geometric series: exact lower and upper rational bounds."""
    y = Fraction(value - 1, value + 1)
    lower = 2 * sum(
        (y ** (2 * j + 1) / (2 * j + 1) for j in range(terms)), Fraction(0)
    )
    tail = 2 * y ** (2 * terms + 1) / ((2 * terms + 1) * (1 - y * y))
    return lower, lower + tail


def upper_neighbor(budget):
    """Bracket log_2(3) by exact integer-power comparisons, without logarithms."""
    a, b, c, d = 1, 1, 2, 1
    while b + d <= budget:
        u, v = a + c, b + d
        if 2 ** u < 3 ** v:
            a, b = u, v
        else:
            c, d = u, v
        assert b * c - a * d == 1
    return c, d


def main():
    cleared, equality = 0, 0
    for prime in (2, 3, 5):
        for b in range(1, 7):
            if b % prime == 0:
                continue
            for a in range(-7, 8):
                for integer in range(-6, 7):
                    numerator = b * integer - a
                    if numerator == 0:
                        assert Fraction(a, b) == integer
                        equality += 1
                        continue
                    assert prime ** valuation(numerator, prime) <= abs(numerator)
                    assert abs(numerator) <= abs(b) * abs(integer) + abs(a)
                    cleared += 1

    for n in range(1, 513):
        assert valuation(4 ** n - 1, 3) == 1 + valuation(n, 3)
        assert valuation(9 ** n - 1, 2) == 3 + valuation(n, 2)
    for a in range(1, 9):
        order, modulus = 2 * 3 ** (a - 1), 3 ** a
        assert pow(2, order, modulus) == 1
        assert pow(2, order // 2, modulus) != 1
        if a > 1:
            assert pow(2, order // 3, modulus) != 1

    example = lift((1, -1, 0, 0, 6), 3, 8)
    assert example == [1, 7, 16, 43, 205, 448, 1906, 6280]
    brute_controls, distance_controls = 0, 0
    for r in range(1, 9):
        coefficients = (2 ** r, -(2 ** r), 0, 0, 4 * 3 ** r)
        roots = lift(coefficients, 3, 24)
        for n in range(1, 8):
            # Independent exhaustive residue enumeration, not the lifting update.
            candidates = [
                x for x in range(1, 3 ** n, 3)
                if evaluate(coefficients, x) % (3 ** n) == 0
            ]
            assert candidates == [roots[n - 1]]
            brute_controls += 1
        for parameter in range(-20, 21):
            x = 1 + 3 * parameter
            value = evaluate(coefficients, x)
            assert value != 0
            v = valuation(value, 3)
            assert v < 24
            assert valuation(x - roots[-1], 3) == v
            distance_controls += 1
        assert 4 * 3 ** r > 2 * (2 ** r)

    log2 = logarithm_interval(2)
    log3 = logarithm_interval(3)
    lower, upper = log3[0] / log2[1], log3[1] / log2[0]
    partial_quotients, convergents = [], []
    p0, p1, q0, q1 = 0, 1, 1, 0
    for n in range(8):
        digit = lower.numerator // lower.denominator
        assert digit == upper.numerator // upper.denominator
        partial_quotients.append(digit)
        p, q = digit * p1 + p0, digit * q1 + q0
        assert p * q1 - p1 * q == (-1 if n % 2 == 0 else 1)
        difference = 2 ** p - 3 ** q
        assert (difference > 0) == (n % 2 == 1)
        convergents.append([p, q])
        lower, upper = 1 / (upper - digit), 1 / (lower - digit)
        p0, p1, q0, q1 = p1, p, q1, q
    assert partial_quotients == [1, 1, 1, 2, 2, 3, 1, 5]
    assert convergents[:6] == [[1, 1], [2, 1], [3, 2], [8, 5], [19, 12], [65, 41]]
    assert 2 ** 8 - 3 ** 5 == 13
    assert 2 ** 19 - 3 ** 12 == -7153

    thresholds = {}
    for s in range(1, 201):
        power3 = 3 ** s
        t = power3.bit_length()
        assert 2 ** (t - 1) < power3 < 2 ** t
        thresholds[s] = Fraction(s * 3 ** (s - 1), 2 ** t - power3)
    for budget in range(1, 201):
        p, q = upper_neighbor(budget)
        actual = max(range(1, budget + 1), key=thresholds.__getitem__)
        assert actual == q
        assert p == (3 ** q).bit_length()
        assert sum(thresholds[s] == thresholds[q] for s in range(1, budget + 1)) == 1

    for j in range(32):
        n = 5 + 8 * j
        m = (n - 1) // 4
        x = n
        for bit in (1, 0, 0):
            assert x % 2 == bit
            x = (3 * x + 1) // 2 if bit else x // 2
        assert m % 2 == 1
        assert 0 < m < n
        assert (3 * m + 1) // 2 == x == (3 * n + 1) // 8
        assert 24 * (n - m) == 18 * n + 6

    # Statements and labels are compared with the immutable integration base.
    statement_pattern = re.compile(
        r"\\begin\{(theorem|lemma|proposition|corollary|definition)\}"
        r".*?\\end\{\1\}", re.DOTALL
    )
    preservation = []
    for filename in OWNED_SECTIONS:
        relative = "research_report/sections/" + filename
        original = subprocess.check_output(
            ["git", "show", BASE + ":" + relative], cwd=ROOT, text=True
        )
        current = (ROOT / relative).read_text()
        previous_statements = [m.group(0) for m in statement_pattern.finditer(original)]
        current_statements = [m.group(0) for m in statement_pattern.finditer(current)]
        assert previous_statements == current_statements, relative
        previous_labels = re.findall(r"\\label\{([^}]+)\}", original)
        current_labels = re.findall(r"\\label\{([^}]+)\}", current)
        assert all(current_labels.count(label) == 1 for label in previous_labels)
        preservation.append({
            "path": relative,
            "unchanged_statement_count": len(previous_statements),
            "retained_label_count": len(previous_labels),
        })

    paths = [HERE / name for name in (
        "RESULTS.md", "SOURCES.md", "references_fragment.bib", "verify_examples.py"
    )]
    paths += [ROOT / "research_report/sections" / name for name in
              ("background_approximation.tex",) + OWNED_SECTIONS]
    receipt = {
        "status": "passed",
        "scope": "Exact expository examples and preservation of existing statements; no external-theorem verification",
        "base_commit": BASE,
        "cleared_nonzero_integer_controls": cleared,
        "zero_equality_alternatives_retained": equality,
        "power_valuation_identities_checked": 1024,
        "multiplicative_orders_checked": 8,
        "hensel_example_residues_mod_3_through_3_to_8": example,
        "independent_exhaustive_root_residue_controls": brute_controls,
        "exact_root_distance_valuation_controls": distance_controls,
        "continued_fraction_partial_quotients": partial_quotients,
        "continued_fraction_convergents": convergents,
        "exact_threshold_envelope_budgets_checked": 200,
        "worked_reduction_certificate_controls": 32,
        "statement_and_label_preservation": preservation,
        "sha256": {
            str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
            for path in paths
        },
    }
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: value for key, value in receipt.items() if key != "sha256"}, indent=2))


if __name__ == "__main__":
    main()
