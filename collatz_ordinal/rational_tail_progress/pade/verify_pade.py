#!/usr/bin/env python3
"""Standard-library verification of cancelled and catalogue Padé bounds."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent


def v2(value: int) -> int:
    assert value != 0
    value = abs(value)
    return (value & -value).bit_length() - 1


def tm_sign(index: int) -> int:
    return 1 - 2 * (index.bit_count() & 1)


def product_mod(a: int, b: int, precision: int) -> int:
    modulus = 1 << precision
    value = a * pow(b, -1, modulus) % modulus
    result = 1
    while value:
        result = result * (1 - value) % modulus
        value = value * value % modulus
    return result


def polynomial_mod(coefficients: list[int], value: int, modulus: int) -> int:
    result = 0
    for coefficient in reversed(coefficients):
        result = (result * value + coefficient) % modulus
    return result


def homogeneous(coefficients: list[int], a: int, b: int, degree: int) -> int:
    assert len(coefficients) <= degree + 1
    return sum(coefficient * a**index * b ** (degree - index)
               for index, coefficient in enumerate(coefficients))


def cancelled(a: int, b: int, m: int) -> tuple[int, int]:
    assert m >= 1
    n = 1 << m
    numerator = b**n - 2 * a**n
    for j in range(m - 1):
        numerator *= b ** (1 << j) - a ** (1 << j)
    denominator = b ** (n - 1) * (b ** (n // 2) + a ** (n // 2))
    return numerator, denominator


def word_offset(word: str) -> tuple[int, int, int]:
    beta = odd = 0
    for time, bit in enumerate(word):
        assert bit in "01"
        if bit == "1":
            beta = 3 * beta + (1 << time)
            odd += 1
    return len(word), odd, beta


def coded_word(length: int, zero: str = "110", one: str = "1110") -> str:
    pieces = []
    count = index = 0
    while count < length:
        block = one if index.bit_count() & 1 else zero
        pieces.append(block)
        count += len(block)
        index += 1
    return "".join(pieces)[:length]


def parity_word(value: int, length: int) -> str:
    result = []
    for _ in range(length):
        bit = value & 1
        result.append(str(bit))
        value = (3 * value + 1) // 2 if bit else value // 2
    return "".join(result)


def rational_parity_word(numerator: int, denominator: int, length: int) -> str:
    value = Fraction(numerator, denominator)
    assert value.denominator & 1
    result = []
    for _ in range(length):
        bit = value.numerator & 1
        result.append(str(bit))
        value = (3 * value + 1) / 2 if bit else value / 2
        assert value.denominator & 1
    return "".join(result)


def catalogue_interval(d: int, n: int) -> tuple[int, int]:
    assert 40 <= d <= 80 and n >= 16 and n & (n - 1) == 0
    return 7 * d * n // 2 + 1, (15 * d - 20) * n // 4 - 14


def choose_catalogue(length: int) -> tuple[int, int]:
    assert length >= 2241
    n = 16
    while catalogue_interval(80, n)[1] < length:
        n *= 2
    for d in range(40, 81):
        lo, hi = catalogue_interval(d, n)
        if lo <= length <= hi:
            assert 14 * d * n + 3 <= 4 * length
            assert 8 * length <= (30 * d - 40) * n - 106
            return d, n
    raise AssertionError("the proved interval covering has failed")


def lifted_fraction(row: dict, a: int, b: int, n: int) -> tuple[int, int]:
    d = row["d"]
    numerator = homogeneous(row["numerator_coefficients_low_first"],
                            a**n, b**n, d)
    denominator = b ** (n - 1) * homogeneous(
        row["denominator_coefficients_low_first"], a**n, b**n, d)
    m = n.bit_length() - 1
    assert 1 << m == n
    for j in range(m):
        numerator *= b ** (1 << j) - a ** (1 << j)
    return numerator, denominator


def catalogue_fraction(row: dict, n: int) -> tuple[int, int]:
    return lifted_fraction(row, 128, 243, n)


def choose_general(p: int, nu: int, constant: int) -> tuple[int, int, int]:
    assert p >= 1 and nu >= 0 and constant > 0
    height_bits = constant.bit_length() + 18
    target = 5 * height_bits - 8 * p - 5 * nu
    n = 1
    if target > 72 * p:
        while 144 * p * n <= target:
            n *= 2
    d = 40
    while (2 * d - 8) * p * n < target:
        d += 1
    assert 40 <= d <= 80
    assert 2 * d * p * n + nu + 1 <= max(80 * p, 6 * height_bits) + nu + 1
    return d, n, height_bits


def main() -> None:
    binary_controls = 0
    largest_binary_precision = 0
    for p in range(1, 13):
        for s in range(p + 1):
            a, b = 1 << p, 3**s
            maximum = max(a, b)
            assert maximum < 4**p
            for m in range(1, 7):
                n = 1 << m
                degree = 3 * n // 2 - 1
                numerator, denominator = cancelled(a, b, m)
                assert numerator & 1 and denominator & 1
                assert abs(numerator) < 2 * maximum**degree
                assert 0 < denominator < 2 * maximum**degree
                original_numerator = (b**n - 2 * a**n)
                for j in range(m):
                    original_numerator *= b ** (1 << j) - a ** (1 << j)
                original_denominator = b ** (n - 1) * (b**n - a**n)
                assert numerator * original_denominator == original_numerator * denominator
                precision = 3 * p * n + 10
                modulus = 1 << precision
                value = product_mod(a, b, precision)
                approximation = numerator * pow(denominator, -1, modulus) % modulus
                assert v2((value - approximation) % modulus) == 3 * p * n + 1
                binary_controls += 1
                largest_binary_precision = max(largest_binary_precision, precision)

    general = []
    block_pairs = (("0", "1"), ("10", "1"), ("110", "1110"),
                   ("1", "1" * 20 + "0"), ("001", "10"))
    for zero, one in block_pairs:
        p, s, beta0 = word_offset(zero + one)
        _, _, beta1 = word_offset(one + zero)
        delta, total = beta0 - beta1, beta0 + beta1
        assert delta
        a, b = 1 << p, 3**s
        nu = v2(delta)
        for h in (0, 1, 2, 308, 999, -17):
            constant = 2 * b * abs(b - a) * abs(h) + b * total + abs(b - a) * abs(delta)
            assert constant > 0
            m = 1
            while True:
                n = 1 << m
                degree = 3 * n // 2 - 1
                exponent = 3 * p * n + nu
                if constant * max(a, b)**degree < 1 << exponent:
                    break
                m += 1
            numerator, denominator = cancelled(a, b, m)
            doubled = b * total * denominator + (b - a) * delta * numerator
            assert doubled % 2 == 0
            kk = doubled // 2
            cleared = b * (b - a) * denominator * h + kk
            assert abs(cleared) < constant * max(a, b)**degree < 1 << exponent
            rational_seed = Fraction(-kk, b * (b - a) * denominator)
            assert rational_seed.denominator & 1
            precision = exponent + 4
            extended = 1 << (precision + 1)
            product = product_mod(a, b, precision + 1)
            twice_seed = (-total * pow(b - a, -1, extended)
                          - delta * pow(b, -1, extended) * product) % extended
            assert twice_seed % 2 == 0
            seed = twice_seed // 2
            modulus = 1 << precision
            seed_m = rational_seed.numerator * pow(rational_seed.denominator, -1, modulus) % modulus
            assert v2((seed - seed_m) % modulus) == exponent
            mismatch = next(index for index, (actual, pattern) in enumerate(
                zip(parity_word(h, exponent + 1), coded_word(exponent + 1, zero, one)))
                if actual != pattern)
            general.append({"zero": zero, "one": one, "p": p, "s": s,
                            "H": h, "N": n, "error_v2": exponent,
                            "first_mismatch_zero_based": mismatch})

    catalogue_path = HERE / "pade_catalogue.json"
    catalogue = json.loads(catalogue_path.read_text())
    rows = catalogue["entries"]
    assert [row["d"] for row in rows] == list(range(40, 81))
    maxima = {"l1_norm": 0, "degree": 0, "constant_coefficient": 0}
    catalogue_errors = []
    for row in rows:
        d = row["d"]
        pp, qq = row["numerator_coefficients_low_first"], row["denominator_coefficients_low_first"]
        assert len(pp) <= d + 1 and len(qq) <= d + 1
        assert pp[0] == qq[0] and qq[0] & 1
        assert sum(qq) % 2 == 0
        # Q(z)=(1-z)P(z) modulo 2 proves that EVERY coefficient of
        # Q(z)P_TM(z)-P(z) is even, including beyond the checked prefix.
        for index in range(d + 2):
            qq_i = qq[index] if index < len(qq) else 0
            pp_i = pp[index] if index < len(pp) else 0
            previous = pp[index - 1] if 1 <= index <= len(pp) else 0
            assert (qq_i - pp_i + previous) % 2 == 0
        assert max(sum(map(abs, pp)), sum(map(abs, qq))) < 1 << 19
        errors = []
        for index in range(2 * d + 1):
            value = sum(coefficient * tm_sign(index - j)
                        for j, coefficient in enumerate(qq) if j <= index)
            if index < len(pp):
                value -= pp[index]
            errors.append(value)
        assert not any(errors[:-1])
        assert errors[-1] == row["leading_error"] and errors[-1] % 4 == 2
        assert row["error_order"] == 2 * d
        maxima["l1_norm"] = max(maxima["l1_norm"], sum(map(abs, pp)), sum(map(abs, qq)))
        maxima["degree"] = max(maxima["degree"], len(pp) - 1, len(qq) - 1)
        maxima["constant_coefficient"] = max(maxima["constant_coefficient"], abs(qq[0]))
        for p, s, n in ((1, 0, 1), (1, 1, 1), (2, 1, 2),
                        (7, 5, 1), (7, 5, 16), (22, 21, 1)):
            expected = 2 * d * p * n + 1
            precision = expected + 12
            modulus = 1 << precision
            a, b = 1 << p, 3**s
            z = a * pow(b, -1, modulus) % modulus
            zz = pow(z, n, modulus)
            rational_value = (polynomial_mod(pp, zz, modulus)
                              * pow(polynomial_mod(qq, zz, modulus), -1, modulus)) % modulus
            for j in range(n.bit_length() - 1):
                rational_value = rational_value * (1 - pow(z, 1 << j, modulus)) % modulus
            product = product_mod(a, b, precision)
            assert v2((product - rational_value) % modulus) == expected
            assert v2((2 * (product - rational_value)) % modulus) == expected + 1
            catalogue_errors.append({"d": d, "p": p, "s": s, "N": n,
                                     "product_error_v2": expected})

    row_lookup = {row["d"]: row for row in rows}
    general_catalogue = []
    for zero, one in block_pairs:
        p, s, beta0 = word_offset(zero + one)
        _, _, beta1 = word_offset(one + zero)
        delta, total = beta0 - beta1, beta0 + beta1
        a, b = 1 << p, 3**s
        nu = v2(delta)
        for h, k in ((0, 1), (1, 1), (308, 1), (999, 1), (-17, 1),
                     (7, 9), (-11, 15), ((1 << 256) + 123, 3**21)):
            constant = (2 * b * abs(b - a) * abs(h)
                        + abs(k) * (b * total + abs(b - a) * abs(delta)))
            d, n, height_bits = choose_general(p, nu, constant)
            numerator, denominator = lifted_fraction(row_lookup[d], a, b, n)
            assert numerator & 1 and denominator & 1
            degree = (d + 1) * n - 1
            norm = max(sum(map(abs, row_lookup[d][key]))
                       for key in ("numerator_coefficients_low_first", "denominator_coefficients_low_first"))
            assert max(abs(numerator), abs(denominator)) <= norm * max(a, b)**degree
            doubled = b * total * denominator + (b - a) * delta * numerator
            assert doubled % 2 == 0
            cleared = b * (b - a) * denominator * h + k * (doubled // 2)
            exponent = 2 * d * p * n + nu
            assert abs(cleared) < (1 << height_bits) * max(a, b)**degree
            assert abs(cleared) < 1 << exponent
            mismatch = next(index for index, (actual, pattern) in enumerate(
                zip(rational_parity_word(h, k, exponent + 1), coded_word(exponent + 1, zero, one)))
                if actual != pattern)
            general_catalogue.append({"zero": zero, "one": one, "target_numerator": h,
                                      "target_denominator": k,
                                      "d": d, "N": n, "height_bits": height_bits,
                                      "error_v2": exponent,
                                      "displayed_bit_bound": max(80 * p, 6 * height_bits) + nu + 1,
                                      "first_mismatch_zero_based": mismatch})

    # These finite inequalities establish interval overlap for ALL dyadic
    # N>=16: their left sides have positive slope in N.
    for d in range(40, 80):
        assert (d - 34) * 16 >= 56
        lo_next, _ = catalogue_interval(d + 1, 16)
        _, hi = catalogue_interval(d, 16)
        assert hi >= lo_next - 1
    assert 15 * 16 >= 14
    assert catalogue_interval(80, 16)[1] >= catalogue_interval(40, 32)[0] - 1
    assert catalogue_interval(40, 16)[0] == 2241
    assert 3**5 < 2**8
    interval_controls = 0
    for length in range(2241, 100001):
        choose_catalogue(length)
        interval_controls += 1

    residuals = []
    for r in range(1, 13):
        length = 2 * 3**r + 1
        if r <= 6:
            h = (3 ** (length + 2) + (29 if r & 1 else 13)) // 64
            actual = parity_word(h, 32)
            pattern = coded_word(32)
            mismatch = next(index for index, (left, right) in enumerate(zip(actual, pattern)) if left != right)
            assert mismatch < 4 * length
            residuals.append({"r": r, "L": length, "method": "direct integer prefix",
                              "first_mismatch_zero_based": mismatch})
        else:
            d, n = choose_catalogue(length)
            row = {"r": r, "L": length, "method": "proved catalogue height bound",
                   "d": d, "N": n, "certified_disagreement_bits": 14 * d * n + 3,
                   "four_L": 4 * length}
            if r <= 8:
                numerator, denominator = catalogue_fraction(row_lookup[d], n)
                h = (3 ** (length + 2) + (29 if r & 1 else 13)) // 64
                cleared = 3105 * denominator * h + 7263 * denominator + 230 * numerator
                assert denominator & 1
                assert abs(cleared) < 1 << (14 * d * n + 2)
                row["direct_cleared_integer_bit_length"] = abs(cleared).bit_length()
            residuals.append(row)

    result = {
        "schema": 1, "status": "passed", "arithmetic": "exact Python integers and fractions",
        "cancelled_binary_controls": binary_controls,
        "largest_cancelled_binary_precision": largest_binary_precision,
        "general_finite_height_controls": general,
        "general_catalogue_height_controls": general_catalogue,
        "catalogue_entries": len(rows), "catalogue_maxima": maxima,
        "catalogue_modular_error_controls": catalogue_errors,
        "interval_finite_controls": interval_controls,
        "interval_theorem": {"all_integer_L_from": 2241, "all_dyadic_N_from": 16,
                             "d_min": 40, "d_max": 80},
        "residual_overlap_controls": residuals,
        "scope": "Universal binary Padé irrationality; every actual H_r disagrees with the fixed 110/1110 Thue-Morse word within 4L_r. No general odd-count or descent theorem.",
        "catalogue_sha256": hashlib.sha256(catalogue_path.read_bytes()).hexdigest(),
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    destination = HERE / "receipt.json"
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "cancelled_binary_controls": binary_controls,
                      "catalogue_entries": len(rows), "catalogue_maxima": maxima,
                      "catalogue_modular_error_controls": len(catalogue_errors),
                      "receipt": str(destination)}))


if __name__ == "__main__":
    main()
