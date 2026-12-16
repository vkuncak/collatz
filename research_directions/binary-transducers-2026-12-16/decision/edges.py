"""Check the Chapter 90 edge identity with the Chapter 19 word generator.

Compare with an independent inverse search on small tables. Integers only.
Run from any directory with Python 3.12. No third-party dependencies.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "isolated-peaks-2026-12-14"))
from word_selection import winning_layers


def slots(limit):
    i, j = 1, 1
    while i <= limit:
        yield i, j
        if 4 * (2**i) < 3 * (3**j):
            i, j = i + 2, j + 1
        else:
            i, j = i + 3, j + 2


def least(y, n):
    if not n:
        return y
    m = min(y, least(2 * y, n - 1))
    if y % 3 == 2:
        m = min(m, least((2 * y - 1) // 3, n - 1))
    return m


def direct(d, c):
    # First whole period above the base, asking for actual smaller visitors.
    r = c + 1  # sufficient upper bound for the loop
    while 3**r >= 2**(c + 1):
        r -= 1
    period = 2**d * 3**r
    count = 0
    for x in range(period, 2 * period):
        y = x
        for _ in range(d):
            y = (3 * y + 1) // 2 if y % 2 else y // 2
        count += least(y, d + c) == x
    return count, r


def check(depth=18, audit=10):
    assert 0 <= audit <= depth
    tree = {(0, 0): (0, 0)}
    lost = Counter()
    live = [1]
    gaps = list(slots(depth))
    print("s ordinary | new removals by (extra steps, extra rises)")
    print("columns   |", *gaps)
    for s, layer in winning_layers(depth, audit):
        parents = []
        for (a, y), v in layer.items():
            h = next(h for h in reversed(range(a)) if (h, y % 3**h) in tree)
            d, b = tree[h, y % 3**h]
            i, j = s - d, a - h
            assert (i, j) in gaps
            lost[d, j] += 1
            assert (a, y) not in tree
            tree[a, y] = s, v
            if s == 5:
                parents.append((v, d, b + 2**d * (y // 3**h), y))
        live.append(len(layer))
        counts = [lost[s - i, j] for i, j in gaps if i <= s]
        assert sum(counts) == len(layer)
        print(s, len(layer), "|", *counts)
        if parents:
            print("at 5 (winner, earlier date, earlier start, height)", sorted(parents))
    checks = 0
    for d in range(audit + 1):
        for c in range(audit + 1 - d):
            measured, r = direct(d, c)
            predicted = live[d] * 3**r - sum(
                lost[d, j] * 3**(r - j) for i, j in gaps if i <= c
            )
            assert predicted == measured, (d, c, predicted, measured)
            checks += 1
    print("exact smaller-visitor checks", checks, "through combined date", audit)


if __name__ == "__main__":
    check()
