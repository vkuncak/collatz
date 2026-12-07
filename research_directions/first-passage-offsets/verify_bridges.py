"""Exact finite controls for the bridge and proof-interface deductions.

These controls do not prove any all-index residual descent statement.
"""

from fractions import Fraction
from itertools import product
from math import comb
import json
from pathlib import Path


def compositions(total, length):
    if length == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - length + 2):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail


def bridge(a):
    total, pairs = sum(a), len(a) // 2
    partial = 0
    for j in range(1, pairs + 1):
        partial += a[2*j-2] + a[2*j-1]
        if pairs * partial > j * total:
            return False
    return True


def inverse_offset(word):
    x = Fraction(0)
    for bit in reversed(word):
        x = (2*x - 1) / 3 if bit else 2*x
    return x


def shortcut(x):
    return (3*x+1)//2 if x & 1 else x//2


def main():
    result = {"scope": "finite exact controls; uniform statements have written proofs"}
    bridge_cases, bridge_words = 0, 0
    for n in (2, 4, 6, 8):
        for total in range(n, 2*n+1):
            good = count = 0
            for a in compositions(total, n):
                count += 1
                good += bridge(a)
                rotations = [a[2*k:] + a[:2*k] for k in range(n//2)]
                assert any(bridge(rot) for rot in rotations)
            assert count == comb(total-1, n-1)
            assert (n//2)*good >= count
            bridge_cases += 1
            bridge_words += count
    result["cyclic_bridge"] = {"parameter_cases": bridge_cases, "words": bridge_words}

    # n=10, D=2, y0/N=4: floor(log_2(3^10*4))+2 = 19.
    n, total, N, y0 = 10, 19, 100, 400
    assert 2**17 <= 3**n*4 < 2**18
    assert 17*total >= 32*n
    passage_words = 0
    for a in compositions(total, n):
        if not bridge(a):
            continue
        y = Fraction(y0)
        first = None
        for k, exponent in enumerate(a, 1):
            y = (3*y+1)/(2**exponent)
            if y < N and first is None:
                first = k
        assert first is not None and 1 <= first <= n
        assert Fraction(3**n*y0, 2**total*N) < Fraction(1, 2)
        passage_words += 1
    result["buffered_passage"] = {"n": n, "total": total, "bridge_words": passage_words}

    # A longer word gives a non-vacuous protected initial segment.
    # Check rotations of deterministic and pseudorandom fixed-total words.
    import random
    rng = random.Random(173)
    n, total, N, y0 = 30, 58, 100, 100*(2**9)
    assert 2**56 <= 3**n*(2**9) < 2**57
    assert 17*total >= 32*n
    long_controls = 0
    for _ in range(1000):
        cuts = sorted(rng.sample(range(1, total), n-1))
        points = [0] + cuts + [total]
        a = tuple(points[i+1]-points[i] for i in range(n))
        for k in range(n//2):
            rotated = a[2*k:] + a[:2*k]
            if not bridge(rotated):
                continue
            y = Fraction(y0)
            first = None
            for index, exponent in enumerate(rotated, 1):
                y = (3*y+1)/(2**exponent)
                if y < N and first is None:
                    first = index
            assert first is not None and n-9 <= first <= n
            long_controls += 1
    result["nonvacuous_buffer_controls"] = long_controls

    injection_words = 0
    for t in range(1, 11):
        offsets = set()
        for word in product((0, 1), repeat=t):
            g = inverse_offset(word)
            assert g not in offsets
            offsets.add(g)
            injection_words += 1
    result["inverse_offset_injectivity"] = injection_words

    non_descent_words = 0
    for m in range(1, 7):
        for blocks in product(((1, 1, 0), (1, 1, 1)), repeat=m):
            word = sum(blocks, ())
            g = inverse_offset(word)
            modulus = 2**len(word)
            x0 = (g.numerator * pow(g.denominator, -1, modulus)) % modulus
            if x0 == 0:
                x0 = modulus
            x = x0
            for bit in word:
                assert (x & 1) == bit
                x = shortcut(x)
                assert x > x0
            non_descent_words += 1
    result["generic_no_descent_prefixes"] = non_descent_words

    # The complete first-passage event can distinguish splits with one pair total.
    times = {}
    for a in ((1, 3), (2, 2), (3, 1)):
        y = Fraction(11)
        for k, exponent in enumerate(a, 1):
            y = (3*y+1)/(2**exponent)
            if y < 9:
                times[str(a)] = k
                break
    assert times == {"(1, 3)": 2, "(2, 2)": 1, "(3, 1)": 1}
    result["full_passage_breaks_pair_measurability"] = times
    result["status"] = "PASS"
    path = Path(__file__).with_name("bridge_receipt.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
