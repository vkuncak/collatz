#!/usr/bin/env python3
"""Exact independent controls for primitive valuation-coded parity words."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


def v2(value):
    assert value != 0
    value = abs(value)
    return (value & -value).bit_length() - 1


def control(index, alphabet):
    return v2(index + 1) % alphabet


def substitution(word, alphabet):
    return tuple(letter for symbol in word for letter in (0, (symbol + 1) % alphabet))


def affine(word):
    odd, beta = 0, 0
    for position, bit in enumerate(word):
        if bit == "1":
            odd += 1
            beta = 3 * beta + 2 ** position
    return len(word), odd, beta


def code_word(blocks, controls, shift=0):
    return "".join(blocks[control(j, len(blocks))]
                   for j in range(shift, shift + controls))


def infinite_prefix(blocks, length, shift=0, prefix=""):
    if len(prefix) >= length:
        return prefix[:length]
    count = (length - len(prefix) + len(blocks[0]) - 1) // len(blocks[0])
    return (prefix + code_word(blocks, count, shift))[:length]


def common_prefix(left, right):
    for i, (a, b) in enumerate(zip(left, right)):
        if a != b:
            return i
    return min(len(left), len(right))


def word_seed_mod(word):
    length, odd, beta = affine(word)
    modulus = 2 ** length
    return -beta * pow(3 ** odd, -1, modulus) % modulus


def rational_mod(value, precision):
    assert value.denominator % 2
    modulus = 2 ** precision
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def actual_word(state, length):
    bits = []
    for _ in range(length):
        bit = state % 2
        bits.append(str(bit))
        state = (3 * state + 1) // 2 if bit else state // 2
    return "".join(bits)


def periodic_seed(word):
    length, odd, beta = affine(word)
    D = 3 ** odd - 2 ** length
    assert D % 2 and D != 0
    assert abs(D) < 3 ** length and 0 <= beta < 3 ** length
    return Fraction(-beta, D), D, beta


def control_checks():
    checks, periodic_matches = 0, 0
    for alphabet in range(2, 9):
        word = (0,)
        for m in range(11):
            N = 2 ** m
            assert word == tuple(control(j, alphabet) for j in range(N))
            for j in range(N - 1):
                assert control(N + j, alphabet) == word[j]
            assert control(2 * N - 1, alphabet) == (m + 1) % alphabet
            assert word[N - 1] == m % alphabet
            periodic_matches += N - 1
            checks += 1
            word = substitution(word, alphabet)
        for symbol in range(alphabet):
            image = (symbol,)
            for _ in range(alphabet):
                image = substitution(image, alphabet)
            assert set(image) == set(range(alphabet))
    return {"alphabet_sizes": [2, 8], "dyadic_exponents": [0, 10],
            "substitution_prefix_checks": checks,
            "individual_periodic_control_agreements": periodic_matches}


CASES = [
    ("110", "101"),
    ("100", "010"),
    ("110", "101", "011"),
    ("000", "101", "111"),
    ("00", "01", "10", "11"),
    ("000", "001", "010", "100", "111"),
    ("11011", "11101", "11110"),
    ("110111", "111011", "111101", "111110"),
]


def approximation_check(blocks, m):
    assert len(set(blocks)) == len(blocks)
    p = len(blocks[0])
    assert all(len(word) == p for word in blocks)
    N = 2 ** m
    word = code_word(blocks, N)
    approx, D, beta = periodic_seed(word)
    d = common_prefix(blocks[m % len(blocks)], blocks[(m + 1) % len(blocks)])
    assert d < p
    expected = p * (2 * N - 1) + d
    precision = expected + 8
    target = infinite_prefix(blocks, precision)
    repeated = (word * ((precision + len(word) - 1) // len(word)))[:precision]
    assert common_prefix(target, repeated) == expected
    residue = word_seed_mod(target)
    error = (residue - rational_mod(approx, precision)) % 2 ** precision
    assert v2(error) == expected
    assert actual_word(residue, precision) == target
    assert actual_word(rational_mod(approx, precision), precision) == repeated
    return expected


def approximation_checks():
    exhaustive = 0
    for p in range(1, 5):
        words = ["".join(bits) for bits in product("01", repeat=p)]
        for left in words:
            for right in words:
                if left != right:
                    approximation_check((left, right), 2)
                    exhaustive += 1
    records = []
    for blocks in CASES:
        errors = [approximation_check(blocks, m) for m in range(10)]
        records.append({"blocks": list(blocks), "dyadic_exponents": [0, 9],
                        "exact_error_valuations": errors})
    return {"exhaustive_ordered_distinct_binary_pairs_through_length_4": exhaustive,
            "multi_symbol_and_multiplier_cases": records}


def series_value(betas, p, odd, precision, shift=0):
    modulus = 2 ** precision
    lam = 2 ** p * pow(3 ** odd, -1, modulus) % modulus
    power, total = 1, 0
    for n in range((precision + p - 1) // p):
        total = (total + betas[(control(n, len(betas)) + shift) % len(betas)] * power) % modulus
        power = power * lam % modulus
    return total


def functional_checks():
    checks = 0
    for blocks in CASES:
        p = len(blocks[0])
        data = [affine(word) for word in blocks]
        if len({row[1] for row in data}) != 1:
            continue
        odd = data[0][1]
        betas = [row[2] for row in data]
        for precision in (17, 64, 255, 1024):
            modulus = 2 ** precision
            lam = 2 ** p * pow(3 ** odd, -1, modulus) % modulus
            for j in range(len(blocks)):
                left = series_value(betas, p, odd, precision, j)
                squared = series_value(betas, 2 * p, 2 * odd, precision, (j + 1) % len(blocks))
                right = (betas[j] * pow(1 - lam * lam, -1, modulus) + lam * squared) % modulus
                assert left == right
                checks += 1
            seed = -series_value(betas, p, odd, precision) * pow(3 ** odd, -1, modulus) % modulus
            target = infinite_prefix(blocks, precision)
            assert seed == word_seed_mod(target)
    return {"vector_functional_equation_checks": checks,
            "precision_bits": [17, 64, 255, 1024]}


def scalar_period_doubling_checks():
    checks = 0
    for p in range(1, 7):
        for odd in range(p + 1):
            a, b = 2 ** p, 3 ** odd
            for m in range(7):
                N = 2 ** m
                expected = (2 * N - 1) * p
                precision = expected + 8
                modulus = 2 ** precision
                series = series_value((0, 1), p, odd, precision)
                numerator = sum(control(j, 2) * a ** j * b ** (N - j)
                                for j in range(N))
                periodic = Fraction(numerator, b ** N - a ** N)
                error = (series - rational_mod(periodic, precision)) % modulus
                assert v2(error) == expected
                checks += 1
    return {"checks": checks, "p_range": [1, 6],
            "odd_count_range_for_each_p": "0..p", "dyadic_exponents": [0, 6],
            "includes_arguments_larger_than_one_in_real_absolute_value": True}


def shifted_approximation(blocks, m, h, prefix):
    p, N = len(blocks[0]), 2 ** m
    assert h < N
    original = code_word(blocks, N)
    rotated = original[p * h:] + original[:p * h]
    rotated_seed, D, Gamma = periodic_seed(rotated)
    t, odd, beta_P = affine(prefix)
    approx = (2 ** t * rotated_seed - beta_P) / 3 ** odd
    d = common_prefix(blocks[m % len(blocks)], blocks[(m + 1) % len(blocks)])
    expected = t + p * (2 * N - 1 - h) + d
    precision = expected + 8
    target = infinite_prefix(blocks, precision, h, prefix)
    residue = word_seed_mod(target)
    assert v2((residue - rational_mod(approx, precision)) % 2 ** precision) == expected
    return expected, D, Gamma, beta_P, odd


def shift_prefix_checks():
    checks = 0
    for blocks in CASES:
        for h in (0, 1, 3, 8, 17):
            m = (h + 1).bit_length()
            for prefix in ("", "0", "1", "101", "00110"):
                shifted_approximation(blocks, m, h, prefix)
                checks += 1
    return {"checks": checks, "control_shifts": [0, 1, 3, 8, 17],
            "prefixes": ["", "0", "1", "101", "00110"]}


def overlap_checks():
    assert 4 ** 4 == 256 > 243 == 3 ** 5
    records = []
    for r in range(1, 7):
        L = 2 * 3 ** r + 1
        H = (3 ** (L + 2) + (29 if r % 2 else 13)) // 64
        assert H + 2 < 3 ** (L + 2)
        for blocks, h, t in ((CASES[0], 0, 0), (CASES[3], 3, 7), (CASES[6], 9, 31)):
            p = len(blocks[0])
            prefix = actual_word(H, t)
            F, N = L + 2 + t + p * (h + 1), 1
            while p * N < 4 * F:
                N *= 2
            assert N > h and p * N < 8 * F
            m = N.bit_length() - 1
            e, D, Gamma, beta_P, odd = shifted_approximation(blocks, m, h, prefix)
            I = D * (3 ** odd * H + beta_P) + 2 ** t * Gamma
            assert abs(I) < 3 ** (p * N + t + L + 2) < 2 ** e
            assert e + 1 < t + 16 * F
            target = infinite_prefix(blocks, e + 1, h, prefix)
            state, mismatch = H, None
            for index, bit in enumerate(target):
                actual = state % 2
                if str(actual) != bit:
                    mismatch = index
                    break
                state = (3 * state + 1) // 2 if actual else state // 2
            assert mismatch is not None and mismatch <= e
            records.append({"r": r, "blocks": list(blocks), "control_shift": h,
                            "actual_prefix_length": t, "N": N,
                            "exact_approximation_error": e,
                            "uniform_linear_bound_exclusive": t + 16 * F,
                            "first_mismatch_zero_based": mismatch})
    # The finite principle deliberately also handles zero cleared numerator.
    approx, D, beta = periodic_seed("01")
    assert approx == 2 and D * 2 + beta == 0
    target = infinite_prefix(("0", "1"), 8)
    assert common_prefix(actual_word(2, 8), target) == 3
    return {"complete_integer_cases": records,
            "zero_cleared_numerator_control": {"H": 2, "periodic_word": "01",
                                                "exact_first_mismatch": 3}}


def expanding_examples():
    records = []
    for k in range(2, 9):
        p = k + 2
        blocks = tuple("1" * (j + 2) + "0" + "1" * (p - j - 3) for j in range(k))
        for word in blocks:
            odd = 0
            for length, bit in enumerate(word, start=1):
                odd += bit == "1"
                assert 3 ** odd > 2 ** length
        records.append({"alphabet": k, "block_length": p, "blocks": list(blocks),
                        "odd_count_per_block": p - 1})
    return records


def main():
    base = Path(__file__).parent
    receipt = {
        "scope": "Exact controls of proved primitive-substitution exclusions and finite overlap; no all-tail descent claim.",
        "control_checks": control_checks(),
        "rational_approximation_checks": approximation_checks(),
        "functional_equation_checks": functional_checks(),
        "scalar_period_doubling_checks": scalar_period_doubling_checks(),
        "shift_and_prefix_checks": shift_prefix_checks(),
        "finite_overlap_checks": overlap_checks(),
        "uniformly_expanding_examples": expanding_examples(),
        "sha256": {name: sha256((base / name).read_bytes()).hexdigest()
                   for name in ("RESULTS.md", "SOURCES.md", "verify_substitutions.py")},
    }
    (base / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "receipt": str(base / "receipt.json"),
                      "exhaustive_pairs": receipt["rational_approximation_checks"]["exhaustive_ordered_distinct_binary_pairs_through_length_4"],
                      "shift_prefix_checks": receipt["shift_and_prefix_checks"]["checks"],
                      "complete_integer_overlap_cases": len(receipt["finite_overlap_checks"]["complete_integer_cases"])}, indent=2))


if __name__ == "__main__":
    main()
