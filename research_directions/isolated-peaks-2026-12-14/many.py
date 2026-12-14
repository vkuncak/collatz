"""Enumerate high starts in a whole bit band. Standard library, Python 3."""

from collections import Counter
from math import comb


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def column(t):
    half = 1 << t
    for x in range(half, 2 * half):
        y, falls = x, 0
        for _ in range(t):
            falls += 1 - y % 2
            y = step(y)
        yield y, falls


def check(t, rows, d, m, g):
    radius = 1 << m
    high = [i for i, (y, _) in enumerate(rows) if y >= 3 ** (t - d)]
    assert high == [i for i, (_, f) in enumerate(rows) if f <= d]
    assert len(high) == sum(comb(t, j) for j in range(d + 1))
    counts = Counter(rows[i][0] for i in high)
    unique = [i for i in high if counts[rows[i][0]] == 1]
    prominent = [
        rows[i][0] for i in unique
        if radius <= i < len(rows) - radius
        and all(rows[i][0] > 3**g * rows[i + j][0]
                for j in range(-radius, radius + 1) if j)
    ]
    reserve = (2 ** (d + g + 1) - 1) * (m + 2 * (d + g) + 2)
    assert len(set(prominent)) == len(prominent)
    assert comb(max(0, t - reserve), d) <= len(prominent)
    assert (t + d) * (len(high) - len(prominent)) <= (reserve + d) * d * len(high)
    print(t, d, radius, 3**g, len(high), len(counts), len(unique), len(prominent))


def main():
    print("t d radius factor high distinct unique prominent")
    for t in (7, 12, 16):
        rows = list(column(t))
        for d, m, g in ((1, 1, 0), (1, 1, 1), (2, 2, 1), (3, 3, 1)):
            check(t, rows, d, m, g)


if __name__ == "__main__":
    main()
