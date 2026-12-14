"""Finite arithmetic in RESIDUE.md. The external delay premise is NOT checked.

Uses integers and fractions only. No data files, network access or packages.
"""
from array import array
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

FLOOR = 2**64
BASE = 2**20
DEPTH = 288
SCALE = 256
START = 5 * SCALE


def ceil_div(a, b):
    return (a + b - 1) // b


def round_up(x):
    """Keep nine leading binary digits, rounding towards positive infinity."""
    shift = max(0, x.bit_length() - 9)
    return ceil_div(x, 1 << shift) << shift


@lru_cache(maxsize=None)
def advance(a):
    """The state a is an upper bound on SCALE times the potential test W."""
    even = round_up(ceil_div(a, 2))
    odd = round_up(ceil_div((3*a + 2*SCALE) * (FLOOR + 1), 2*FLOOR))
    assert 2*even >= a
    assert 2*FLOOR*odd >= (3*a + 2*SCALE) * (FLOOR + 1)
    return even, odd


def surviving():
    """counts[m] bounds the number of exceptional m-bit classes."""
    states = {START: 1}
    counts = [1]
    for _ in range(DEPTH):
        next_states = defaultdict(int)
        for state, multiplicity in states.items():
            for dest in advance(state):
                if dest > START:
                    next_states[dest] += multiplicity
        states = next_states
        counts.append(sum(states.values()))
        assert counts[-1] <= 2*counts[-2]
    return counts


def check_short_words(counts, length=14):
    """Independent parity enumeration. Check every intermediate rounding."""
    for m in range(1, length+1):
        total = 0
        seen = set()
        for start in range(2**m):
            x = FLOOR + start
            word = 0
            a = START
            alive = True
            for j in range(m):
                bit = x % 2
                word += bit << j
                if bit:
                    x = (3*x + 1)//2
                    raw = Q(3*a + 2*SCALE, 2)*(1 + Q(1, FLOOR))
                else:
                    x //= 2
                    raw = Q(a, 2)
                exact = ceil_div(raw.numerator, raw.denominator)
                size = 1
                while exact >= 512*size:
                    size *= 2
                rounded = ceil_div(exact, size)*size
                assert rounded == advance(a)[bit]
                a = rounded
                alive &= a > START
            seen.add(word)
            total += alive
        assert len(seen) == 2**m and total == counts[m]


def high_log(counts):
    # exp(0.694) > 2, so ln 2 < 0.694.
    ln2 = Q(694, 1000)
    assert sum(ln2**i / factorial(i) for i in range(6)) > 2
    body = Q(0)
    for u in range(64, 1000):
        m = min(DEPTH, u-6)
        body += counts[m] * (2*ln2/(9*2**m) + Q(2, 3*2**u))
    tail = Q(3712, 9) * Q(29, 32)**200
    assert 1 + Q(5, 2)*(1 + Q(2, 3*FLOOR)) <= Q(3501, 1000)
    # Include one odd multiple of 3, the boundary term and a short final block.
    total = Q(3501, 1000)*(body + tail + Q(1, 3*FLOOR)) + Q(5 + DEPTH, FLOOR)
    assert body < Q(17150, 10**6) and tail < Q(12, 10**7)
    assert total < Q(601, 10000)
    return total


def small():
    """Exact first arrival counts below BASE, using the first smaller input."""
    times = array("H", [0, 0])
    rises = array("H", [0, 0])
    powers = {0: 1}
    best, bt, bh = 1, 0, 0
    for x in range(2, BASE):
        y, t, h = x, 0, 0
        while y >= x:
            t += 1
            assert t < 5000
            if y % 2:
                h += 1
                y = (3*y + 1)//2
            else:
                y //= 2
        t += times[y]
        h += rises[y]
        times.append(t)
        rises.append(h)
        if h not in powers:
            powers[h] = 3**h
        assert 1000 * 2**t < 1254 * x * powers[h]
        if best * powers[bh] * 2**t > x * powers[h] * 2**bt:
            best, bt, bh = x, t, h
    assert (best, bt, bh) == (993, 61, 32)
    print("Below", BASE, "first maximizing start, time and rises", best, bt, bh)


def delay_record():
    """Check the cited trajectory. This cannot verify that it was a record."""
    x = 28_019_077_177_231_758_495
    assert x > FLOOR
    y, t, h = x, 0, 0
    while y != 1:
        t += 1
        assert t <= 2456
        if y % 2:
            y = (3*y + 1)//2
            h += 1
        else:
            y //= 2
    assert (t, h, t+h) == (1531, 925, 2456)
    print("Cited start", x, "has ordinary delay", t+h, "(record status external)")


def main():
    counts = surviving()
    check_short_words(counts)
    for m in (58, 80, 128, 192, DEPTH):
        print("Surviving words at length", m, counts[m])
    bound = high_log(counts)
    print("High segment log correction <", Q(601, 10000))
    small()
    delay_record()
    # External premise: from every 0 < y < FLOOR the shortcut first hit
    # takes at most 2500 steps. We only need the time to get below BASE.
    r = Q(61, 1000)
    assert bound < Q(601, 10000)
    assert Q(601, 10000) + Q(2500, 3*BASE) < r
    upper = Q(1254, 1000)*(1 + r + r*r/(2*(1-r)))
    assert upper < Q(4, 3)
    print("With the stated external delay premise, residue <", upper, "< 4/3")


if __name__ == "__main__":
    main()
