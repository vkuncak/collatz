#!/usr/bin/env python3
"""Exact targeted inversion checks and certified density-tail arithmetic.

This checks a one-odd-run ancestor template, not universal Collatz coverage.
Only the standard library is used. Outputs stay beside this script.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import isqrt
import json
from pathlib import Path


def v3(n: int) -> int:
    assert n > 0
    exponent = 0
    while n % 3 == 0:
        n //= 3
        exponent += 1
    return exponent


@lru_cache(None)
def least_expanding_a(b: int) -> int:
    assert b >= 0
    a = 1
    while 3**a <= 1 << (a + b):
        a += 1
    assert 3**a > 1 << (a + b)
    if a > 1:
        assert 3 ** (a - 1) < 1 << (a - 1 + b)
    return a


def replay(m: int, a: int, b: int) -> int:
    x = m
    for _ in range(a):
        assert x % 2
        x = (3 * x + 1) // 2
    for _ in range(b):
        assert x % 2 == 0
        x //= 2
    assert x % 2
    return x


def targeted_minimum(n: int):
    """Exact smallest ancestor in the 1^a 0^b template, or None."""
    assert n > 1 and n % 2
    candidates = []
    for b in range(n.bit_length() - 1):
        z = (n << b) + 1
        a = v3(z)
        if not a or 3**a <= 1 << (a + b):
            continue
        t = z // 3**a
        m = (t << a) - 1
        assert 0 < m < n
        assert a <= n.bit_length() - 1 and b < a
        assert replay(m, a, b) == n
        if b:
            assert t % 2  # exactly a initial odd steps
        else:
            assert t % 2 == 0  # stops inside the initial maximal odd run
        candidates.append((m, a, b))
    return min(candidates) if candidates else None


def complete_small_start_enumeration(limit: int):
    """Independent elementary forward enumeration of all smaller odd starts."""
    witnesses = defaultdict(list)
    for m in range(1, limit, 2):
        x, a = m, 0
        while x % 2:
            x = (3 * x + 1) // 2
            a += 1
            if x % 2 and m < x <= limit:
                witnesses[x].append((m, a, 0))
        b = 0
        while x % 2 == 0:
            x //= 2
            b += 1
        if m < x <= limit:
            witnesses[x].append((m, a, b))
    return witnesses


def fraction_record(x: Fraction):
    with localcontext() as ctx:
        ctx.prec = 50
        decimal = str(Decimal(x.numerator) / Decimal(x.denominator))
    return {"numerator": x.numerator, "denominator": x.denominator, "decimal": decimal}


def discrete_log_two(target: int, modulus: int, order: int) -> int:
    """Baby-step/giant-step; every returned exponent is checked exactly."""
    width = isqrt(order) + 1
    baby = {}
    power = 1
    for j in range(width):
        baby.setdefault(power, j)
        power = (2 * power) % modulus
    inverse_giant = pow(pow(2, width, modulus), -1, modulus)
    value = target
    for i in range(width + 1):
        if value in baby:
            exponent = (i * width + baby[value]) % order
            assert pow(2, exponent, modulus) == target
            return exponent
        value = value * inverse_giant % modulus
    raise AssertionError("primitive-root discrete log not found")


def main() -> None:
    out = Path(__file__).resolve().parent
    target_limit = 4095
    direct = complete_small_start_enumeration(target_limit)
    decisions = []
    by_residue = Counter()
    for n in range(3, target_limit + 1, 2):
        arithmetic = targeted_minimum(n)
        expected = min(direct[n]) if direct[n] else None
        assert arithmetic == expected, (n, arithmetic, expected)
        if n % 3 == 0:
            assert arithmetic is None
        if n % 3 == 2:
            assert arithmetic is not None
        if n % 3 == 1 and arithmetic:
            assert arithmetic[2] % 2 == 1
        decisions.append([n, arithmetic])
        by_residue[(n % 3, arithmetic is not None)] += 1

    class_records = []
    disjoint = []
    density = Fraction(0)
    maximum_b = 31
    for b in range(1, maximum_b + 1, 2):
        a = least_expanding_a(b)
        modulus = 3**a
        residue = -pow(1 << b, -1, modulus) % modulus
        assert residue % 3 == 1
        containing = next((r for r in disjoint if residue % r["modulus"] == r["residue"]), None)
        record = {"b": b, "a": a, "modulus": modulus, "residue": residue,
                  "contained_in_b": containing["b"] if containing else None}
        if not containing:
            disjoint.append(record)
            density += Fraction(1, 2 * modulus)
        if b >= 3:
            assert a >= least_expanding_a(b - 2) + 3
        class_records.append(record)
    assert least_expanding_a(1) == 2 and least_expanding_a(3) == 6
    next_a = least_expanding_a(maximum_b + 2)
    tail = Fraction(27, 52 * 3**next_a)
    assert density + tail <= Fraction(79, 1404)

    mersenne_classes = []
    for b in range(1, 10, 2):
        a = least_expanding_a(b)
        modulus = 3**a
        order = 2 * 3 ** (a - 1)
        assert pow(2, order, modulus) == 1
        assert pow(2, order // 2, modulus) != 1
        if a >= 2:
            assert pow(2, order // 3, modulus) != 1
        target = (1 - pow(1 << b, -1, modulus)) % modulus
        exponent = discrete_log_two(target, modulus, order)
        assert exponent % 2 and exponent >= a + 1
        mersenne_classes.append({"b": b, "a": a, "L_residue": exponent, "L_modulus": order})
    assert mersenne_classes[-1]["L_residue"] == 20795329
    assert mersenne_classes[-1]["L_modulus"] == 28697814

    exponent_limit = 501
    mersenne_decisions = []
    uncovered_odd = 0
    finite_bound_checks = 0
    for exponent in range(2, exponent_limit + 1):
        n = (1 << exponent) - 1
        witness = targeted_minimum(n)
        if exponent % 2 == 0:
            assert witness is None
        else:
            # Independent membership in the complete finite list of minimal-a congruences.
            admissible_b = [b for b in range(1, exponent - 1, 2)
                            if least_expanding_a(b) <= exponent - 1
                            and ((n << b) + 1) % (3 ** least_expanding_a(b)) == 0]
            assert bool(witness) == bool(admissible_b)
            uncovered_odd += witness is None
            if witness:
                assert witness[2] % 2
        assert Fraction(uncovered_odd) >= Fraction(73 * exponent, 2340) - 2
        finite_bound_checks += 1
        mersenne_decisions.append({"L": exponent, "covered": witness is not None,
                                  "a": witness[1] if witness else None,
                                  "b": witness[2] if witness else None})
    explicit_family_checks = []
    for r in range(1, 6):
        exponent = 2 * 3**r + 1
        assert targeted_minimum((1 << exponent) - 1) is None
        explicit_family_checks.append({"r": r, "L": exponent})

    certificate = {
        "schema": "one-odd-run-inverse-class-certificate-v1",
        "maximum_b": maximum_b,
        "classes": class_records,
        "disjoint_b_values": [r["b"] for r in disjoint],
        "target_density_lower": fraction_record(density),
        "target_density_upper": fraction_record(density + tail),
        "uncomputed_tail_upper": fraction_record(tail),
        "odd_one_mod_three_uncovered_density_lower": fraction_record(Fraction(1, 6) - density - tail),
        "odd_one_mod_three_uncovered_density_upper": fraction_record(Fraction(1, 6) - density),
        "mersenne_classes": mersenne_classes,
        "mersenne_decisions": mersenne_decisions,
    }
    certificate_bytes = (json.dumps(certificate, indent=2) + "\n").encode()
    (out / "class_certificate.json").write_bytes(certificate_bytes)
    receipt = {
        "schema": "one-odd-run-inverse-barrier-checks-v1",
        "status": "all_exact_checks_passed",
        "arithmetic": "unbounded integers, exact Fraction bounds; decimals are display only",
        "target_limit": target_limit,
        "odd_targets_compared_with_all_smaller_starts": len(decisions),
        "small_target_decisions_sha256": sha256(json.dumps(decisions, separators=(",", ":")).encode()).hexdigest(),
        "small_target_counts": [{"mod3": residue, "covered": covered, "count": count}
                                for (residue, covered), count in sorted(by_residue.items())],
        "target_density_classes_checked": len(class_records),
        "mersenne_exponent_limit": exponent_limit,
        "mersenne_finite_bound_checks": finite_bound_checks,
        "explicit_family_controls": explicit_family_checks,
        "certificate_sha256": sha256(certificate_bytes).hexdigest(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "complete small-target inversion checks and exact finite density certificates; no universal Collatz or infinite-union density assumption",
    }
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"],
                      "small_targets": len(decisions),
                      "target_density_lower": fraction_record(density),
                      "target_density_upper": fraction_record(density + tail),
                      "uncovered_target_density_lower": fraction_record(Fraction(1, 6) - density - tail),
                      "mersenne_classes": mersenne_classes,
                      "uncovered_odd_exponents_through_limit": uncovered_odd}, indent=2))


if __name__ == "__main__":
    main()
