#!/usr/bin/env python3
"""Exact parameter coding for the residual family's actual Collatz tails.

No repository imports, floating point, huge residual starts, or searches
for unproved coverage are used by the modular classifiers.
"""

from __future__ import annotations

import hashlib
import json
from math import comb
from pathlib import Path


def collatz(n: int) -> int:
    return (3 * n + 1) // 2 if n & 1 else n // 2


def valuation_two(n: int) -> int:
    if n == 0:
        raise ValueError("zero has no finite valuation")
    n = abs(n)
    return (n & -n).bit_length() - 1


def checkpoint_mod(u: int, precision: int, odd_branch: bool) -> int:
    """H_epsilon(u) modulo 2**precision, without constructing L or N."""
    if u < 0 or precision < 0:
        raise ValueError("nonnegative u and precision required")
    a, c = (3, 29) if odd_branch else (1, 13)
    exponent_modulus = 1 << (precision + 3)
    modulus = 1 << (precision + 6)
    exponent = (a * pow(9, u, exponent_modulus) + 1) % exponent_modulus
    numerator = (3 * pow(9, exponent, modulus) + c) % modulus
    assert numerator % 64 == 0
    return numerator // 64


def checkpoint_mod_base_three(r: int, precision: int) -> int:
    """Independent route: construct 3**r, but never the outer power."""
    if r < 0 or precision < 0:
        raise ValueError("nonnegative index and precision required")
    exponent = 2 * 3**r + 3
    modulus = 1 << (precision + 6)
    numerator = (pow(3, exponent, modulus) + (29 if r & 1 else 13)) % modulus
    assert numerator % 64 == 0
    return numerator // 64


def second_checkpoint_mod(r: int, precision: int) -> int:
    """W_r modulo 2**precision by modular exponent reduction."""
    if r < 1 or precision < 1:
        raise ValueError("positive index and precision required")
    d = 5 if r & 1 else 4
    exponent_modulus = 1 << (precision + d - 2)
    inner_modulus = exponent_modulus // 2
    exponent = 2 * (pow(3, r, inner_modulus) + 1) % exponent_modulus
    modulus = 1 << (precision + d)
    numerator = (pow(3, exponent, modulus) - 1) % modulus
    assert numerator % (1 << d) == 0
    return numerator >> d


def parity_word(n: int, length: int) -> tuple[int, ...]:
    word = []
    for _ in range(length):
        word.append(n & 1)
        n = collatz(n)
    return tuple(word)


def encode_word(word: tuple[int, ...]) -> int:
    return sum(bit << i for i, bit in enumerate(word))


def word_residue(word: tuple[int, ...]) -> int:
    """Inverse affine parity cylinder, using chronological offset updates."""
    odd_count = 0
    beta = 0
    for i, bit in enumerate(word):
        if bit not in (0, 1):
            raise ValueError("binary word required")
        if bit:
            beta = 3 * beta + (1 << i)
            odd_count += 1
    modulus = 1 << len(word)
    if modulus == 1:
        return 0
    return -beta * pow(3**odd_count, -1, modulus) % modulus


def lift_word(word: tuple[int, ...], odd_branch: bool) -> int:
    """Unique u modulo 2**len(word) realizing this actual H-tail."""
    u = 0
    for q, bit in enumerate(word):
        if bit not in (0, 1):
            raise ValueError("binary word required")
        next_bit = parity_word(checkpoint_mod(u, q + 1, odd_branch), q + 1)[q]
        u += (bit ^ next_bit) << q
    assert parity_word(checkpoint_mod(u, len(word), odd_branch), len(word)) == word
    return u


def lift_value(residue: int, precision: int, odd_branch: bool) -> int:
    """Independent lift of value bits, with no Collatz iteration."""
    u = 0
    for q in range(precision):
        difference = checkpoint_mod(u, q + 1, odd_branch) - residue
        u += ((difference >> q) & 1) << q
    assert checkpoint_mod(u, precision, odd_branch) == residue % (1 << precision)
    return u


def verify() -> dict:
    counts: dict[str, int] = {}
    actual_examples = []
    initial_steps = 0
    for r in range(1, 9):
        length = 2 * 3**r + 1
        start = (1 << length) - 1
        suffix = (0, 1, 0, 0, 0, 1) if r & 1 else (0, 1, 0, 0, 1, 0)
        word = (1,) * length + suffix
        n, odd_count, numerator_multiplier, denominator_multiplier = start, 0, 1, 1
        for bit in word:
            assert n & 1 == bit
            n = collatz(n)
            numerator_multiplier *= 3 if bit else 1
            denominator_multiplier *= 2
            odd_count += bit
            assert numerator_multiplier >= denominator_multiplier
            initial_steps += 1
        expected = (3 ** (length + 2) + (29 if r & 1 else 13)) // 64
        assert n == expected
        assert odd_count == length + 2
        assert numerator_multiplier == 3 ** (length + 2)
        assert denominator_multiplier == 1 << (length + 6)
        assert n % (1 << 128) == checkpoint_mod(r // 2, 128, bool(r & 1))
        actual_examples.append({"r": r, "L": length, "steps": len(word), "odd_steps": odd_count})
    counts["direct_initial_trajectories"] = 8
    counts["direct_initial_steps"] = initial_steps

    count = 0
    for r in range(1, 257):
        for precision in (1, 4, 16, 31, 64, 127):
            assert checkpoint_mod(r // 2, precision, bool(r & 1)) == checkpoint_mod_base_three(r, precision)
            count += 1
    counts["independent_base_three_controls"] = count

    count = 0
    for odd_branch in (False, True):
        for u in range(128):
            for k in range(0, 65, 4):
                v = u + ((1 + 2 * (u % 4)) << k)
                precision = k + 2
                difference = checkpoint_mod(v, precision, odd_branch) - checkpoint_mod(u, precision, odd_branch)
                assert valuation_two(difference) == k
                count += 1
    counts["H_isometry_controls"] = count

    count = 0
    for r in range(1, 65):
        for k in range(1, 13):
            s = r + (1 << k)
            expected = k if r & 1 else k + 1
            precision = expected + 2
            difference = second_checkpoint_mod(s, precision) - second_checkpoint_mod(r, precision)
            assert valuation_two(difference) == expected
            count += 1
    counts["W_valuation_controls"] = count

    count = 0
    word_hashes = []
    for odd_branch in (False, True):
        for q in range(1, 13):
            values = []
            codes = []
            histogram = [0] * (q + 1)
            for u in range(1 << q):
                residue = checkpoint_mod(u, q, odd_branch)
                word = parity_word(residue, q)
                values.append(residue)
                codes.append(encode_word(word))
                histogram[sum(word)] += 1
                count += 1
            assert sorted(values) == list(range(1 << q))
            assert sorted(codes) == list(range(1 << q))
            assert histogram == [comb(q, s) for s in range(q + 1)]
            word_hashes.append({
                "odd_branch": odd_branch,
                "q": q,
                "parity_permutation_sha256": hashlib.sha256(
                    b"".join(code.to_bytes((q + 7) // 8, "little") for code in codes)
                ).hexdigest(),
            })
    counts["complete_parameter_word_controls"] = count

    nbits = 128
    digest = hashlib.sha256(b"actual residual parity lifting controls").digest()
    patterns = {
        "all_zero": (0,) * nbits,
        "all_one": (1,) * nbits,
        "alternating_01": tuple(i % 2 for i in range(nbits)),
        "alternating_10": tuple(1 - i % 2 for i in range(nbits)),
        "runs_111000": tuple(int(i % 6 < 3) for i in range(nbits)),
        "hash_bits": tuple((digest[i // 8] >> (i % 8)) & 1 for i in range(nbits)),
    }
    lift_examples = []
    for odd_branch in (False, True):
        for name, word in patterns.items():
            u = lift_word(word, odd_branch)
            residue = word_residue(word)
            assert parity_word(residue, len(word)) == word
            assert u == lift_value(residue, len(word), odd_branch)
            assert parity_word(checkpoint_mod(u + (1 << nbits), nbits + 1, odd_branch), nbits) == word
            bit0 = parity_word(checkpoint_mod(u, nbits + 1, odd_branch), nbits + 1)[-1]
            bit1 = parity_word(checkpoint_mod(u + (1 << nbits), nbits + 1, odd_branch), nbits + 1)[-1]
            assert bit0 != bit1
            lift_examples.append({"odd_branch": odd_branch, "pattern": name, "bits": nbits, "u": u})
    counts["independent_128_bit_word_lifts"] = len(lift_examples)

    count = 0
    for h in range(1, 6):
        for e in range(1, 6):
            at_w = (1,) * h + (0,) * e + (1,)
            u = lift_word(at_w[1:], True)
            r = 2 * u + 1
            assert parity_word(second_checkpoint_mod(r, len(at_w)), len(at_w)) == at_w
            count += 1
    for e in range(1, 9):
        at_w = (1,) + (0,) * e + (1,)
        u = lift_word(at_w[2:], False)
        if u == 0:
            u += 1 << (len(at_w) - 2)
        r = 2 * u
        assert parity_word(second_checkpoint_mod(r, len(at_w)), len(at_w)) == at_w
        count += 1
    counts["maximal_phase_class_controls"] = count

    all_one_examples = []
    for q in (4, 8, 16, 32, 64, 128):
        row = {"q": q}
        for odd_branch in (False, True):
            u = lift_word((1,) * q, odd_branch)
            assert checkpoint_mod(u, q, odd_branch) == (1 << q) - 1
            row["odd_r" if odd_branch else "even_r"] = 2 * u + int(odd_branch)
        all_one_examples.append(row)

    directory = Path(__file__).resolve().parent
    return {
        "status": "passed",
        "scope": "Exact actual-tail parameter classification; no uniform crossing claim.",
        "counts": counts,
        "actual_checkpoint_examples": actual_examples,
        "parity_permutation_hashes": word_hashes,
        "independent_lift_examples": lift_examples,
        "all_one_tail_classes_modulo_2_to_q_plus_1": all_one_examples,
        "sha256": {
            name: hashlib.sha256((directory / name).read_bytes()).hexdigest()
            for name in ("STRUCTURE.md", "structure.py")
        },
    }


if __name__ == "__main__":
    receipt = verify()
    target = Path(__file__).resolve().with_name("receipt.json")
    target.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "counts": receipt["counts"]}, indent=2))
