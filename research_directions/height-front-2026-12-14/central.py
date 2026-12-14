"""Reproduce the small tables and compare two exact counting methods.

No probabilistic sampling. The printing of the normalized count is
the only floating-point operation. All splits use strict lower cuts.
"""
from fractions import Fraction
from itertools import product
from math import comb


def step(x):
    return (3*x + 1) // 2 if x % 2 else x // 2


def forward(n, t):
    column = list(range(n))
    seen = set(column)
    for _ in range(t):
        column = [step(x) for x in column]
        seen.update(column)
    return seen


def program(t):
    """One instruction for each word in order of increasing rise count.

    With i steps and h rises the first source and first destination
    occur below 2**i and 3**h. To append a prescribed parity we may
    have to take one more binary period of the old source.
    """
    for h in range(t + 1):
        for i in range(h, t + 1):
            for bits in product((0, 1), repeat=i):
                if sum(bits) != h:
                    continue
                x = y = 0
                q = 1
                for j, bit in enumerate(bits):
                    if y % 2 != bit:
                        x += 2**j
                        y += q
                    y = step(y)
                    q *= 3**bit
                assert x < 2**i and y < q == 3**h
                yield i, q, y, 2**i*y - q*x


def table(n, t, l, commands):
    """Number >= l and sum of all values. Intervals store exclusive ends."""
    old = {}
    size = weight = 0
    for i, q, r, c in commands:
        p = q
        while (p, r % p) not in old and p > 1:
            p //= 3
        a = old.get((p, r % p), 0)
        b = (q*n + c + 2**i - 1) // 2**i
        if b <= a:
            continue
        old[q, r] = b
        # Number of terms r+q*j strictly below the argument.
        def before(z):
            return (z + q - 1 - r) // q

        lo, hi = before(a), before(b)
        size += max(0, hi - before(max(l, a)))
        weight += (hi - lo) * (2*r + q*(hi + lo - 1)) // 2
    return size, weight


def check():
    pairs = 0
    for t in range(10):
        commands = list(program(t))
        assert len(commands) == 2**(t+1) - 1
        for i in range(t+1):
            rows = [(q, c) for k, q, _, c in commands if k == i]
            assert sum(Fraction(c, 2**i) for _, c in rows) == 2**i * Fraction(i, 4)
            for h in range(i+1):
                assert sum(q == 3**h for q, _ in rows) == comb(i, h)
        for n in range(34):
            values = forward(n, t)
            for l in {0, 1, n, 3*n // 2, 2*n, max(values, default=0)}:
                assert table(n, t, l, commands) == (sum(y >= l for y in values), sum(values))
                pairs += 1
    print(f"{pairs} comparisons of count and sum passed")


if __name__ == "__main__":
    check()
    print(" n    starts   steps    threshold   distinct   sum           high    scaled")
    for j in range(1, 6):
        n, t, l = 16**j, 4*j, 27**j
        ys = forward(n, t)
        high = sum(y >= l for y in ys)
        print(f"{j:2d}{n:10d}{t:8d}{l:13d}{len(ys):11d}{sum(ys):16d}"
              f"{high:8d}    {high * (27/256)**j:.8f}")
    print(" n    starts  steps      cut   below    total    sum below       sum total")
    for j in range(1, 3):
        n, t, l = 256**j, 8*j, 432**j
        ys = forward(n, t)
        small = {y for y in ys if y < l}
        print(f"{j:2d}{n:10d}{t:7d}{l:9d}{len(small):8d}{len(ys):9d}"
              f"{sum(small):13d}{sum(ys):16d}")
