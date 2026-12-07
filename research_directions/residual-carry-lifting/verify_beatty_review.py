#!/usr/bin/env python3
"""Independent exact controls for the Beatty carry-pruning review."""
from fractions import Fraction
from pathlib import Path
import json


def compositions(s, n):
    if n == 1:
        yield (s,)
    else:
        for a in range(1, s - n + 2):
            for rest in compositions(s - a, n - 1):
                yield (a,) + rest


def offset(word):
    value = Fraction()
    for a in word:
        value = (3 * value + 1) / 2**a
    return value


def rot(u):
    if u >= 0:
        return Fraction(2 ** ((3**u).bit_length() - 1), 3**u)
    return Fraction(3 ** (-u), 2 ** ((3 ** (-u)).bit_length()))


maxima = [Fraction()]
argmax = [[]]
for length in range(1, 13):
    values = [sum((rot(i - j) for i in range(length)), Fraction()) for j in range(length)]
    maxima.append(max(values))
    argmax.append([j for j, value in enumerate(values) if value == maxima[-1]])
assert maxima[12] == Fraction(2349463, 262144)
remainder_gap = max(1 + maxima[t] - Fraction(3 * (t + 1), 4) for t in range(12))
assert remainder_gap == Fraction(5, 9)
assert all(rot(-u) > rot(12 - u) for u in range(1, 12))

base_left = 3 * (2**163 - 1)
base_right = 2**44 * 163**15
assert base_left > base_right
assert 164**15 < 2 * 163**15

formal_classes = 0
formal_words = 0
for initial_exponent in (3, 7, 12):
    for slack in range(4):
        initial_floor = (3**initial_exponent).bit_length() - 1
        denominator_exponent = initial_floor - slack
        for n in range(1, 6):
            upper = [(3 ** (initial_exponent + i)).bit_length() - 1 - denominator_exponent for i in range(n + 1)]
            for s in range(n, min(upper[n], n + 5) + 1):
                values = []
                for word in compositions(s, n):
                    running = 0
                    allowed = True
                    for i, a in enumerate(word, start=1):
                        running += a
                        allowed &= running <= upper[i]
                    if allowed:
                        values.append(offset(word))
                        formal_words += 1
                cut = [0] + [min(upper[i], s - n + i) for i in range(1, n + 1)]
                maximal_word = tuple(cut[i] - cut[i - 1] for i in range(1, n + 1))
                assert all(a >= 1 for a in maximal_word)
                assert sum(maximal_word) == s
                assert offset(maximal_word) == max(values)
                formal_classes += 1

actual_examples = []
for r, count in ((2, 13), (4, 1), (5, 660)):
    L = 2 * 3**r + 1
    N = 2**L - 1
    c = 29 if r % 2 else 13
    H = (3 ** (L + 2) + c) // 64
    b = (H & -H).bit_length() - 1
    z = H >> b
    T0 = L + 6 + b
    y = z
    total = 0
    word = []
    survived = y >= N
    for i in range(1, count + 1):
        dividend = 3 * y + 1
        a = (dividend & -dividend).bit_length() - 1
        y = dividend >> a
        word.append(a)
        total += a
        survived &= y >= N
        if r >= 4 and survived:
            assert total <= (3 ** (L + i + 2)).bit_length() - 1 - T0
    F = offset(word)
    base = Fraction(3**count * z, 2**total)
    assert base + F == y
    assert survived
    next_odd = (base.numerator // base.denominator) + 1
    if next_odd % 2 == 0:
        next_odd += 1
    carry = (F - (next_odd - base)) / 2
    assert carry.denominator == 1 and carry >= 0
    if r in (2, 5):
        assert carry == 0
    if r >= 4:
        Gamma = Fraction(3 ** (L + count + 2), 2 ** (T0 + total))
        eta = Fraction(2**T0, 3 ** (L + 2))
        q, t = divmod(count - 1, 12)
        block_cap = Gamma * (eta + q * maxima[12] + maxima[t]) / 3
        assert F <= block_cap
        assert F < Gamma * (Fraction(count, 4) + Fraction(5, 27))
    actual_examples.append({"r": r, "n": count, "s": total, "survives": survived, "carry": int(carry)})

receipt = {
    "status": "passed",
    "scope": "Independent finite controls for the written review; no uniform residual descent inference",
    "crossing_base_ratio_floor": base_left // base_right,
    "rotation_maxima_0_through_12": [str(x) for x in maxima],
    "rotation_argmax_0_through_12": argmax,
    "remainder_gap": str(remainder_gap),
    "formal_classes": formal_classes,
    "formal_words": formal_words,
    "actual_examples": actual_examples,
}
Path(__file__).with_name("beatty_review_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
