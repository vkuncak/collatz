#!/usr/bin/env python3
"""Independent exact controls for late repetitions and description bounds."""

from hashlib import sha256
from itertools import product
from pathlib import Path
import json


def step(value):
    return (3 * value + 1) // 2 if value % 2 else value // 2


def parity(value, length):
    result = []
    for _ in range(length):
        result.append(value % 2)
        value = step(value)
    return tuple(result)


def affine(word):
    multiplier, offset = 1, 0
    for position, bit in enumerate(word):
        if bit:
            multiplier *= 3
            offset = 3 * offset + 2 ** position
    return multiplier, offset


def valuation_two(value):
    assert value != 0
    value = abs(value)
    return (value & -value).bit_length() - 1


def all_words(maximum_length):
    return [word for length in range(1, maximum_length + 1)
            for word in product((0, 1), repeat=length)]


def guard_controls():
    words = all_words(7)
    checks = 0
    for initial in range(1, 128):
        actual = parity(initial, 7)
        for word in words:
            power, beta = affine(word)
            integral = (power * initial + beta) % 2 ** len(word) == 0
            assert integral == (actual[:len(word)] == word)
            checks += 1
    assert affine((1, 0)) == (3, 1)
    assert parity(1, 20) == (1, 0) * 10
    return {"checks": checks, "positive_input_range": [1, 127],
            "all_word_lengths": [1, 7],
            "fixed_point_counterexample": {"initial": 1, "word": "10"}}


def exact_controls():
    words = all_words(6)
    checks = fixed = pre_crossing = height_checks = 0
    largest = {"copies": -1}
    for r in range(1, 9):
        L = 2 * 3 ** r + 1
        n, c = L + 2, 29 if r % 2 else 13
        N, power_n = 2 ** L - 1, 3 ** n
        H = (power_n + c) // 64
        assert 64 * H == power_n + c
        current, a, beta_P, crossed = H, 0, 0, False
        for q in range(65):
            power_a = 3 ** a
            assert current * 2 ** q == power_a * H + beta_P
            if power_n * power_a < 2 ** (L + 6 + q):
                crossed = True
            if not crossed:
                assert current >= N
            for word in words:
                p = len(word)
                power, beta_V = affine(word)
                D = power - 2 ** p
                C = D * (c * power_a + 64 * beta_P) + 64 * 2 ** q * beta_V
                delta = D * current + beta_V
                E = D * power_n * power_a + C
                assert E == 2 ** (q + 6) * delta
                assert D % 2 and C % 2
                assert max(abs(D), abs(C)) < 157 * 3 ** (q + p)
                assert 157 * 3 ** (q + p) < 2 ** (2 * (q + p) + 8)
                if not crossed and p <= L // 2:
                    assert delta != 0
                    assert 3 ** p < N
                    pre_crossing += 1
                if delta == 0:
                    assert D < 0
                    assert current < 3 ** p
                    assert parity(current, 3 * p) == word * 3
                    fixed += 1
                else:
                    valuation = valuation_two(delta)
                    assert valuation_two(E) == q + 6 + valuation
                    copies = valuation // p
                    observed = parity(current, (copies + 1) * p)
                    assert observed[:copies * p] == word * copies
                    assert observed[copies * p:] != word
                    if copies > largest["copies"]:
                        largest = {"r": r, "prefix_length": q,
                                   "word": "".join(map(str, word)),
                                   "copies": copies, "valuation": valuation}
                if word == (1,):
                    assert D == beta_V == 1
                    assert C > 2 ** (q + 6)
                    height_checks += 1
                checks += 1
            bit = current % 2
            if bit:
                a += 1
                beta_P = 3 * beta_P + 2 ** q
            current = step(current)
    return {"checks": checks, "r_range": [1, 8],
            "prefix_lengths": [0, 64], "all_word_lengths": [1, 6],
            "pre_crossing_short_word_nonvanishing_checks": pre_crossing,
            "affine_fixed_point_cases_after_crossing": fixed,
            "all_odd_target_height_checks": height_checks,
            "largest_repetition": largest}


def canonical_residue(r, precision):
    n = 2 * 3 ** r + 3
    c = 29 if r % 2 else 13
    numerator = pow(3, n, 2 ** (precision + 6)) + c
    assert numerator % 64 == 0
    return (numerator // 64) % 2 ** precision


def modular_controls():
    words = [tuple(map(int, word)) for word in
             ("0", "1", "01", "10", "110", "1110", "001", "101", "1110110")]
    prefix_lengths = (0, 1, 2, 3, 8, 16, 31, 64, 127)
    checks, largest = 0, {"copies": -1}
    for r in range(9, 129):
        L, n = 2 * 3 ** r + 1, 2 * 3 ** r + 3
        c = 29 if r % 2 else 13
        for q in prefix_lengths:
            # Even a wholly even prefix cannot cross at these short lengths.
            assert L >= 2 * q + 7
            for word in words:
                p = len(word)
                power, beta_V = affine(word)
                D = power - 2 ** p
                precision = 32
                while True:
                    initial = canonical_residue(r, q + precision)
                    prefix = parity(initial, q)
                    power_a, beta_P = affine(prefix)
                    a = sum(prefix)
                    current = initial
                    for _ in prefix:
                        current = step(current)
                    residue = (D * current + beta_V) % 2 ** precision
                    if residue:
                        break
                    precision *= 2
                    assert precision <= 4096
                valuation = valuation_two(residue)
                C = D * (c * power_a + 64 * beta_P) + 64 * 2 ** q * beta_V
                E_residue = (D * pow(3, n + a, 2 ** (q + precision + 6)) + C)
                E_residue %= 2 ** (q + precision + 6)
                assert valuation_two(E_residue) == q + 6 + valuation
                copies = valuation // p
                replay_length = (copies + 1) * p
                initial = canonical_residue(r, q + replay_length)
                actual = parity(initial, q + replay_length)[q:]
                assert actual[:copies * p] == word * copies
                assert actual[copies * p:] != word
                if copies > largest["copies"]:
                    largest = {"r": r, "prefix_length": q,
                               "word": "".join(map(str, word)),
                               "copies": copies, "valuation": valuation}
                checks += 1
    return {"checks": checks, "r_range": [9, 128],
            "prefix_lengths": list(prefix_lengths),
            "words": ["".join(map(str, word)) for word in words],
            "largest_repetition": largest}


def effective_cutoff(C, d, blocks):
    degree = d + blocks
    r = max(1, degree)
    factor = C * 10 ** (17 * blocks)
    while 8 * 3 ** r < factor * (r + 1) ** degree:
        r += 1
    assert (r + 2) ** degree < 3 * (r + 1) ** degree
    assert C * (r + 1) ** d < 3 ** r
    return {"C": C, "d": d, "maximum_blocks": blocks,
            "uniform_sufficient_index": r,
            "exact_base_margin": str(8 * 3 ** r - factor * (r + 1) ** degree),
            "monotonicity_margin": str(3 * (r + 1) ** degree - (r + 2) ** degree)}


def forced_window_controls():
    controls = []
    for r in range(2, 9):
        x, c = 3 ** r, 29 if r % 2 else 13
        L, Q = 2 * x + 1, x - 3
        power = 3 ** (L + 2)
        assert power > 2 ** (L + 6 + Q)
        current = (power + c) // 64
        previous, runs, odds, bits = None, 0, 0, []
        for q in range(1, Q + 1):
            bit = current % 2
            bits.append(bit)
            if bit != previous:
                runs += 1
            previous = bit
            if bit:
                odds += 1
                power *= 3
            current = step(current)
            assert power > 2 ** (L + 6 + q)
        assert Q < runs * (6 * 10 ** 16 * (r + 1)) ** runs
        controls.append({"r": r, "tail_window": Q, "constant_runs": runs,
                         "odd_count": odds,
                         "parity_sha256": sha256(bytes(bits)).hexdigest()})
    return controls


def main():
    K0 = 22000 * 41 ** 6 * 8
    assert K0 == 836018346416000
    assert 20 * K0 == 16720366928320000 < 2 * 10 ** 16
    assert 2 * 57 ** 2 < 4 * 41 ** 2
    assert 8 * 3 + 5 < 3 ** 4
    assert 3 ** 4 > 2 ** 6
    configurations = [(j, 0, j) for j in (1, 2, 4, 8)]
    configurations += [(1, 2, j) for j in (1, 2, 4)]
    configurations += [(1000, 2, 4)]
    base = Path(__file__).parent
    receipt = {
        "scope": "Exact late-prefix arithmetic and effective structural cutoffs; no proof of uniform actual-tail odd-count balance.",
        "Yu_height_coefficient_majorant": K0,
        "Yu_combined_majorant": 20 * K0,
        "guard_controls": guard_controls(),
        "actual_integer_controls": exact_controls(),
        "large_index_modular_controls": modular_controls(),
        "forced_no_crossing_window_controls": forced_window_controls(),
        "effective_description_cutoffs": [effective_cutoff(*args) for args in configurations],
        "sha256": {name: sha256((base / name).read_bytes()).hexdigest()
                   for name in ("verify_arithmetic.py", "RESULTS.md", "SOURCES.md")},
    }
    (base / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
