#!/usr/bin/env python3
"""Exact checks for prefix replacements and the finite coverage boundary.

Only Python's standard library is used.  The catalogue is read as data;
no modules from another research component are imported.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent
CATALOGUE = HERE.parent / "pade" / "pade_catalogue.json"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def v2(value: int) -> int:
    assert value
    value = abs(value)
    return (value & -value).bit_length() - 1


def word(length: int) -> str:
    pieces: list[str] = []
    total = index = 0
    while total < length:
        block = "1110" if index.bit_count() & 1 else "110"
        pieces.append(block)
        total += len(block)
        index += 1
    return "".join(pieces)[:length]


def affine(bits: str) -> tuple[int, int]:
    odd = beta = 0
    for position, bit in enumerate(bits):
        if bit == "1":
            beta = 3 * beta + (1 << position)
            odd += 1
        else:
            assert bit == "0"
    assert 0 <= beta < 3 ** len(bits)
    return odd, beta


def parity_bits(value: int, length: int) -> str:
    bits = []
    for _ in range(length):
        odd = value & 1
        bits.append(str(odd))
        value = (3 * value + 1) // 2 if odd else value // 2
    return "".join(bits)


def rational_bits(value: Fraction, length: int) -> str:
    assert value.denominator & 1
    bits = []
    for _ in range(length):
        odd = value.numerator & 1
        bits.append(str(odd))
        value = (3 * value + 1) / 2 if odd else value / 2
        assert value.denominator & 1
    return "".join(bits)


def product_mod(precision: int) -> int:
    modulus = 1 << precision
    z = 128 * pow(243, -1, modulus) % modulus
    result = 1
    while z:
        result = result * (1 - z) % modulus
        z = z * z % modulus
    return result


def seed_mod(precision: int) -> int:
    modulus = 1 << precision
    return (-269 * pow(115, -1, modulus)
            - 2 * pow(27, -1, modulus) * product_mod(precision)) % modulus


def transfer(seed: int, reference: str, replacement: str,
             precision: int) -> int:
    assert len(reference) == len(replacement)
    az, bz = affine(reference)
    ap, bp = affine(replacement)
    modulus = 1 << precision
    return ((3**az * seed + bz - bp)
            * pow(3**ap, -1, modulus)) % modulus


def homogeneous(coefficients: list[int], u: int, v: int,
                degree: int) -> int:
    return sum(c * u**i * v ** (degree - i)
               for i, c in enumerate(coefficients))


def approximation(row: dict, n: int) -> tuple[int, int]:
    assert n >= 1 and n & (n - 1) == 0
    degree = row["d"]
    numerator = homogeneous(row["numerator_coefficients_low_first"],
                            128**n, 243**n, degree)
    denominator = 243 ** (n - 1) * homogeneous(
        row["denominator_coefficients_low_first"], 128**n, 243**n, degree)
    power = 1
    while power < n:
        numerator *= 243**power - 128**power
        power *= 2
    assert numerator & 1 and denominator & 1
    return numerator, denominator


def interval(degree: int, n: int) -> tuple[int, int]:
    return 7 * degree * n // 2 + 1, (15 * degree - 20) * n // 4 - 14


def choose(length: int) -> tuple[int, int]:
    assert length >= 2241
    n = 16
    while interval(80, n)[1] < length:
        n *= 2
    for degree in range(40, 81):
        low, high = interval(degree, n)
        if low <= length <= high:
            assert 14 * degree * n + 3 <= 4 * length
            assert 8 * length <= (30 * degree - 40) * n - 106
            return degree, n
    raise AssertionError("a gap in the proved interval cover")


def cleared_numerator(h: Fraction, reference: str, replacement: str,
                      numerator: int, denominator: int) -> int:
    az, bz = affine(reference)
    ap, bp = affine(replacement)
    return (3105 * denominator * 3**ap * h.numerator
            + h.denominator * 3**az * (7263 * denominator + 230 * numerator)
            - 3105 * h.denominator * denominator * (bz - bp))


def checkpoint(r: int) -> tuple[int, int]:
    length = 2 * 3**r + 1
    numerator = 3 ** (length + 2) + (29 if r & 1 else 13)
    assert numerator % 64 == 0
    value = numerator // 64
    assert 0 < 32 * value < 3 ** (length + 2)
    return length, value


def main() -> None:
    raw = CATALOGUE.read_bytes()
    entries = json.loads(raw)["entries"]
    by_degree = {row["d"]: row for row in entries}
    assert sorted(by_degree) == list(range(40, 81))

    # A finite convolution and a polynomial identity modulo two certify
    # the entire formal-series error, rather than just sampled valuations.
    max_norm = 0
    for degree, row in sorted(by_degree.items()):
        a = row["numerator_coefficients_low_first"]
        b = row["denominator_coefficients_low_first"]
        assert len(a) <= degree + 1 and len(b) <= degree + 1
        assert a[0] == b[0] and a[0] & 1
        norm = max(sum(map(abs, a)), sum(map(abs, b)))
        assert norm < 1 << 19
        max_norm = max(max_norm, norm)
        for n in range(2 * degree + 1):
            coefficient = sum(c * (1 - 2 * ((n - i).bit_count() & 1))
                              for i, c in enumerate(b) if i <= n)
            coefficient -= a[n] if n < len(a) else 0
            if n < 2 * degree:
                assert coefficient == 0
            else:
                assert v2(coefficient) == 1
        for n in range(degree + 2):
            expected = ((a[n] if n < len(a) else 0)
                        - (a[n - 1] if 0 <= n - 1 < len(a) else 0))
            actual = b[n] if n < len(b) else 0
            assert (actual - expected) % 2 == 0

    # The two interval inequalities have positive slope in N; checking
    # their minimal admissible coefficients is an exact symbolic control.
    assert interval(40, 16)[0] == 2241
    minimum_degree_overlap = min((j - 34) * 16 - 56 for j in range(40, 80))
    assert minimum_degree_overlap == 40
    assert 15 * 16 - 14 == 226

    # All replacements through length nine are verified by forward parity
    # replay from the transported seed, not merely the affine identity.
    reference = word(8960)
    precision = 96
    seed = seed_mod(precision)
    assert parity_bits(seed, precision) == reference[:precision]
    replacement_controls = 0
    for d in range(10):
        z = reference[:d]
        for encoded in range(1 << d):
            p = format(encoded, f"0{d}b") if d else ""
            transformed = transfer(seed, z, p, precision)
            assert parity_bits(transformed, d + 64) == p + reference[d:d + 64]
            replacement_controls += 1
    assert replacement_controls == 1023

    # Exact error remains unchanged by arbitrary finite-prefix transport.
    transported_errors = []
    for degree, n in [(40, 1), (53, 2), (80, 4)]:
        u, den = approximation(by_degree[degree], n)
        error = 14 * degree * n + 2
        precision = error + 8
        modulus = 1 << precision
        true_seed = seed_mod(precision)
        approximate_seed = (-(7263 * den + 230 * u)
                            * pow(3105 * den, -1, modulus)) % modulus
        assert v2((true_seed - approximate_seed) % modulus) == error
        count = 0
        for d in [0, 1, 2, 7, 16, 64]:
            for p in {reference[:d], "0" * d, "1" * d, ("01" * d)[:d]}:
                true_p = transfer(true_seed, reference[:d], p, precision)
                approximate_p = transfer(approximate_seed, reference[:d], p, precision)
                assert v2((true_p - approximate_p) % modulus) == error
                count += 1
        transported_errors.append({"degree": degree, "N": n,
                                   "exact_seed_error": error, "prefixes": count})

    # Complete finite boundary: only the actual prefix can postpone the
    # disagreement to position d. Every alternative P already fails sooner.
    boundary = []
    traces: dict[int, str] = {}
    total_pairs = 0
    for r in range(1, 7):
        length, h = checkpoint(r)
        bits = parity_bits(h, len(reference))
        traces[r] = bits
        next_disagreement = [len(reference)] * len(reference)
        next_index = len(reference)
        for position in range(len(reference) - 1, -1, -1):
            if bits[position] != reference[position]:
                next_index = position
            next_disagreement[position] = next_index
        max_agreement = 0
        minimum_slack = len(reference)
        pairs = 2241 - length
        for d in range(pairs):
            endpoint = next_disagreement[d] + 1
            deadline = 4 * (length + d)
            assert d < endpoint <= deadline <= len(reference)
            max_agreement = max(max_agreement, next_disagreement[d] - d)
            minimum_slack = min(minimum_slack, deadline - endpoint)
        total_pairs += pairs
        boundary.append({"r": r, "L": length, "prefix_lengths": pairs,
                         "actual_bits": len(reference),
                         "longest_agreement_after_d": max_agreement,
                         "minimum_deadline_slack": minimum_slack,
                         "actual_word_sha256": digest(bits.encode())})
    assert total_pairs == 11256
    assert [row["longest_agreement_after_d"] for row in boundary] == [4, 4, 8, 7, 9, 10]
    assert [row["minimum_deadline_slack"] for row in boundary] == [27, 71, 218, 651, 1947, 5834]

    # Integer checks of the complete numerator bound in the non-finite
    # region, allowing actual, zero, one, and alternating replacement words.
    height_controls = []
    for r in [7, 8]:
        length, h = checkpoint(r)
        actual = parity_bits(h, 1024)
        for d in [0, 1, 16, 64, 256, 1024]:
            degree, n = choose(length + d)
            u, den = approximation(by_degree[degree], n)
            row = by_degree[degree]
            norm = max(sum(map(abs, row["numerator_coefficients_low_first"])),
                       sum(map(abs, row["denominator_coefficients_low_first"])))
            common_bound = norm * 243 ** ((degree + 1) * n - 1)
            assert abs(u) <= common_bound and abs(den) <= common_bound
            error = 14 * degree * n + 2
            count = 0
            for p in {actual[:d], "0" * d, "1" * d, ("01" * d)[:d]}:
                integer = cleared_numerator(Fraction(h), reference[:d], p, u, den)
                assert abs(integer) < common_bound * 3**d * (3105 * h + 10598)
                assert abs(integer) < (1 << 28) * 3 ** (length + d - 3 + 5 * (degree + 1) * n)
                assert abs(integer) < 1 << error
                count += 1
            height_controls.append({"r": r, "prefix_length": d, "degree": degree,
                                    "N": n, "seed_error": error, "prefixes": count})

    # Rational targets include zero, negative values, and nonintegral
    # odd-denominator values. This checks the height transfer used in the
    # lacunary irrationality theorem without assuming positivity.
    rational_controls = []
    for target in [Fraction(0), Fraction(1), Fraction(-1), Fraction(7, 3),
                   Fraction(-269, 115), Fraction(1001, 127)]:
        constant = 3105 * abs(target.numerator) + 10598 * target.denominator
        budget = 1
        while constant >= (1 << 9) * 3 ** (budget + 2):
            budget += 1
        d = 2241 - budget
        p = rational_bits(target, d)
        degree, n = choose(budget + d)
        u, den = approximation(by_degree[degree], n)
        integer = cleared_numerator(target, reference[:d], p, u, den)
        error = 14 * degree * n + 2
        assert abs(integer) < (1 << 28) * 3 ** (budget + d - 3 + 5 * (degree + 1) * n)
        assert abs(integer) < 1 << error
        rational_controls.append({"target": str(target), "height_budget": budget,
                                  "prefix_length": d, "degree": degree, "N": n})

    # A single zero-to-one change has no cancellation in its 3-power
    # translation denominator. Check both the explicit formula and parity.
    single_defects = 0
    a = beta = 0
    precision = 4104
    modulus = 1 << precision
    seed = seed_mod(precision)
    for position, bit in enumerate(reference[:4096]):
        if bit == "0":
            assert position > 0 and reference[position - 1] == "1"
            correction = 2 * beta + (1 << position)
            assert correction % 3 != 0
            assert Fraction(correction, 3 ** (a + 1)).denominator == 3 ** (a + 1)
            assert 3 * a >= 2 * position
            if single_defects < 20:
                modified = ((seed * pow(3, -1, modulus))
                            - correction * pow(3 ** (a + 1), -1, modulus)) % modulus
                p = reference[:position] + "1"
                assert modified == transfer(seed, reference[:position + 1], p, precision)
                assert parity_bits(modified, position + 16) == p + reference[position + 1:position + 16]
            single_defects += 1
        else:
            beta = 3 * beta + (1 << position)
            a += 1

    # The floor-log lower bound is checked using integers only. These are
    # controls of the stated finite traces, not evidence for extrapolation.
    hamming_controls = 0
    for r, bits in traces.items():
        length = 2 * 3**r + 1
        mismatches = 0
        for q, (actual, template) in enumerate(zip(bits, reference), start=1):
            mismatches += actual != template
            lower = 0
            power = 4
            while 4 * length * power <= 4 * length + 3 * q:
                lower += 1
                power *= 4
            assert mismatches >= lower
            hamming_controls += 1

    receipt = {
        "status": "passed",
        "scope": "Exact finite certificate and controls; uniform theorems are proved in COVERAGE.md.",
        "catalogue": {"entries": len(entries), "maximum_norm": max_norm,
                      "all_formal_error_and_mod2_identities": True,
                      "sha256": digest(raw)},
        "all_prefix_replacements_through_length": 9,
        "replacement_controls": replacement_controls,
        "transported_errors": transported_errors,
        "small_boundary": boundary,
        "small_boundary_pairs": total_pairs,
        "actual_bits_generated": sum(row["actual_bits"] for row in boundary),
        "transferred_integer_heights": height_controls,
        "rational_height_controls": rational_controls,
        "single_defect_no_cancellation_controls": single_defects,
        "hamming_lower_bound_finite_controls": hamming_controls,
        "source_hashes": {
            "COVERAGE.md": digest((HERE / "COVERAGE.md").read_bytes()),
            "verify_coverage.py": digest(Path(__file__).read_bytes()),
        },
    }
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "boundary_pairs": total_pairs,
                      "actual_bits": receipt["actual_bits_generated"],
                      "prefix_controls": replacement_controls,
                      "catalogue_entries": len(entries),
                      "single_defect_controls": single_defects}, sort_keys=True))


if __name__ == "__main__":
    main()
