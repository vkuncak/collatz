#!/usr/bin/env python3
"""Exact finite controls for the paper-173 geometry/application audit.

This does not test FT or prove any uniform residual factor-count bound.
No long trajectory is replayed.  The large residual checks evaluate one
power and the six known suffix steps at each r, retaining only bit lengths.
All arithmetic assertions use integers or fractions; no floating-point
logarithm decides a boundary.
"""

from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
import json


def words(maximum: int, *, empty: bool = False):
    if empty:
        yield ""
    for length in range(1, maximum + 1):
        for bits in product("01", repeat=length):
            yield "".join(bits)


def inverse_affine(word: str):
    """Compose inverse branches in their chronological word order."""
    offset, slope = Fraction(0), Fraction(1)
    for bit in word:
        if bit == "1":
            offset -= slope / 3
            slope *= Fraction(2, 3)
        else:
            slope *= 2
    return offset, slope


def forward_coefficients(word: str):
    """Independently append forward steps: (a*x+beta)/2**t."""
    a, beta, power = 1, 0, 1
    for bit in word:
        if bit == "1":
            a, beta = 3 * a, 3 * beta + power
        power *= 2
    return a, beta, power


def shortcut(state: Fraction):
    assert state.denominator & 1
    bit = state.numerator & 1
    return ((3 * state + 1) / 2 if bit else state / 2), str(bit)


def replay(state: Fraction, word: str):
    for expected in word:
        state, actual = shortcut(state)
        assert actual == expected
    return state


def anchor(word: str):
    offset, slope = inverse_affine(word)
    assert slope != 1
    return offset / (1 - slope)


def height(value: Fraction):
    return max(abs(value.numerator), value.denominator)


def factors(word: str, order: int):
    return {word[i : i + order] for i in range(len(word) - order + 1)}


def v2_integer(value: int):
    assert value
    value = abs(value)
    return (value & -value).bit_length() - 1


def anchors_and_transport():
    signs = {"positive": 0, "negative": 0, "zero": 0}
    rotations = 0
    for word in words(8):
        q = anchor(word)
        a, beta, power = forward_coefficients(word)
        offset, slope = inverse_affine(word)
        assert offset == Fraction(-beta, a)
        assert slope == Fraction(power, a)
        assert q == Fraction(beta, power - a)
        assert gcd(q.denominator, 6) == 1
        assert height(q) <= 6 ** len(word)
        assert replay(q, word) == q
        signs["positive" if q > 0 else "negative" if q < 0 else "zero"] += 1
        shifted = q
        for j in range(len(word)):
            assert shifted == anchor(word[j:] + word[:j])
            shifted, _ = shortcut(shifted)
            rotations += 1

    count = 0
    for period in words(5):
        for shift in range(len(period)):
            phased = period[shift:] + period[:shift]
            for length in range(2 * len(period) + 1):
                interval = (phased * 3)[:length]
                if length:
                    qin = anchor(phased)
                    rotation = length % len(period)
                    qout = anchor(phased[rotation:] + phased[:rotation])
                    gv, lv = inverse_affine(interval)
                    assert gv + lv * qout == qin
                else:
                    qin = qout = Fraction(0)
                for prefix in words(2, empty=True):
                    gu, lu = inverse_affine(prefix)
                    gwhole, lwhole = inverse_affine(prefix + interval)
                    r = gu + lu * qin
                    assert gwhole == r - lwhole * qout
                    z = Fraction(-5, 7)
                    source = gwhole + lwhole * z
                    assert replay(source, prefix + interval) == z
                    denominator = prod({qin.denominator, qout.denominator})
                    for coordinate in (denominator * r, denominator * qout):
                        remaining = coordinate.denominator
                        while remaining % 3 == 0:
                            remaining //= 3
                        assert remaining == 1
                    count += 1
    return {
        "all_nonempty_period_words_max_length": 8,
        "period_words": sum(signs.values()),
        "anchor_sign_counts": signs,
        "rotation_checks": rotations,
        "transport_period_max_length": 5,
        "transport_prefix_max_length": 2,
        "transport_cases": count,
        "transport_endpoint": "-5/7",
        "examples": {w: str(anchor(w)) for w in ("0", "1", "10", "100", "110")},
    }


def periodic_agreement():
    periods = list(words(6))
    pairs = agreements = 0
    for left in periods:
        for right in periods:
            p, q = len(left), len(right)
            pairs += 1
            if all(left[i % p] == right[i % q] for i in range(p + q)):
                assert all(left[i % p] == right[i % q] for i in range(lcm(p, q)))
                agreements += 1
    return {"maximum_period": 6, "pairs": pairs, "agreeing_pairs": agreements}


def finite_factor_boundaries():
    general = boundary = canonical = 0
    for word in words(10):
        total = len(word)
        counts = {n: len(factors(word, n)) for n in range(1, total + 1)}
        for n in range(1, total + 1):
            assert counts[n] <= total - n + 1
            for split in range(total + 1):
                assert counts[n] <= split + len(factors(word[split:], n))
                general += 1
            for k in range(1, n + 1):
                assert counts[k] <= counts[n] + n - k
                boundary += 1
    for initial_ones in (3, 5, 7, 9):
        for suffix in ("010001", "010010"):
            prefix = "1" * initial_ones + suffix
            for tail in words(7, empty=True):
                for n in range(1, initial_ones + 1):
                    assert len(factors(prefix + tail, n)) <= len(factors(tail, n)) + n + 6
                    canonical += 1
    return {
        "all_nonempty_binary_words_max_length": 10,
        "general_prefix_cases": general,
        "finite_order_boundary_cases": boundary,
        "canonical_prefix_cases": canonical,
        "canonical_initial_one_lengths": [3, 5, 7, 9],
        "canonical_tail_max_length": 7,
    }


def slopes_and_offset_identity():
    starts = [Fraction(x) for x in (127, 308, -127, -1)]
    starts += [Fraction(1, 5), Fraction(-5, 7), Fraction(13, 9), Fraction(-37, 15)]
    slope_cases = offset_cases = 0
    for start in starts:
        states, slopes, bits = [start], [Fraction(1)], []
        correction = Fraction(1)
        for t in range(40):
            state = states[-1]
            following, bit = shortcut(state)
            bits.append(bit)
            slopes.append(slopes[-1] * (Fraction(2, 3) if bit == "1" else 2))
            states.append(following)
            if bit == "1":
                correction *= abs(1 + 1 / (3 * state))
            if following:
                assert slopes[-1] == abs(start) / abs(following) * correction
                slope_cases += 1
            else:
                break
        word = "".join(bits)
        for begin in range(len(word)):
            for length in range(min(8, len(word) - begin) + 1):
                offset, _ = inverse_affine(word[begin : begin + length])
                weighted = -sum(
                    (slopes[j] / 3 for j in range(begin, begin + length) if word[j] == "1"),
                    Fraction(0),
                )
                assert slopes[begin] * offset == weighted
                offset_cases += 1
    return {"signed_rational_starts": [str(x) for x in starts], "slope_cases": slope_cases, "offset_cases": offset_cases}


def rational_agreement_bound():
    cases = 0
    for period in words(5):
        q = anchor(period)
        for length in range(1, 13):
            word = (period * (length // len(period) + 1))[:length]
            g, slope = inverse_affine(word)
            for endpoint in (Fraction(-5, 7), Fraction(13, 9)):
                x = g + slope * endpoint
                if x == q:
                    continue
                integer = x.denominator * q.denominator * (x - q)
                assert integer.denominator == 1
                assert v2_integer(integer.numerator) >= length
                assert 2**length <= abs(integer)
                cases += 1
    return {"constructed_same_prefix_rational_pairs": cases, "maximum_matching_length": 12}


def residual_heights():
    rows = []
    for r in range(1, 13):
        length = 2 * 3**r + 1
        constant = 29 if r % 2 else 13
        power = 3**length
        numerator = 9 * power + constant
        assert numerator % 64 == 0
        checkpoint = numerator // 64
        original = (1 << length) - 1
        n_original = original.bit_length() - 1
        n_checkpoint = checkpoint.bit_length() - 1
        assert n_original == length - 1
        assert n_checkpoint == numerator.bit_length() - 7
        assert power // 9 < checkpoint < power // 3
        assert 1 << (length - 1) < original
        suffix = "010001" if r % 2 else "010010"
        state = power - 1
        for bit in suffix:
            assert str(state & 1) == bit
            state = (3 * state + 1) // 2 if bit == "1" else state // 2
        assert state == checkpoint
        if r >= 2:
            assert 2 * n_checkpoint < 4 * length < 3 * n_checkpoint
            assert 5 * n_checkpoint <= 8 * length < 6 * n_checkpoint
            assert length + 6 <= 2 * n_original
            assert 3 * (n_original + 6) <= 4 * n_original
            assert 3 * n_original >= length + 6 + n_original
            assert 8 * length - 1 - n_checkpoint <= 5 * n_checkpoint
        rows.append({
            "r": r, "L": length, "c": constant,
            "n_N": n_original, "n_H": n_checkpoint,
            "max_K_direct_within_5L_plus_6": (5 * length + 6) // n_original,
            "max_K_H_within_4L": (4 * length) // n_checkpoint,
            "max_K_H_within_8L": (8 * length) // n_checkpoint,
        })
    return {"rows": rows, "trajectory_steps_per_r": 6, "large_integers_serialized": False}


def main():
    result = {
        "schema": 1,
        "status": "passed_exact_finite_controls",
        "scope": "Finite controls only; no FT verification, no uniform actual factor-count claim, and no long-trajectory replay.",
        "anchors_and_transport": anchors_and_transport(),
        "periodic_phase_agreement": periodic_agreement(),
        "finite_factor_boundaries": finite_factor_boundaries(),
        "slope_and_offset_identities": slopes_and_offset_identity(),
        "rational_agreement_bound": rational_agreement_bound(),
        "residual_heights": residual_heights(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
