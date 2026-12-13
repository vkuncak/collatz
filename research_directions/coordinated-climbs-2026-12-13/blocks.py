#!/usr/bin/env python3
"""Exact search for n separated even inputs and a short positive start.

Each 20-step block has one even input, in position 2..17 (zero based).
All congruences use x+1.  The algorithm never tests a floating-point inequality.
"""
import argparse
from bisect import bisect_left
from math import prod


def row(n, j):
    modulus = 1 << (20*n)
    return [(-(1 << (20*j+i)) * pow(3, -(19*j+i), modulus)) % modulus
            for i in range(2, 18)]


def play(x, offsets, m=0):
    """Independent replay on the original shortcut clock."""
    n = len(offsets)
    assert (1 << (m+17*n-1)) <= x < (1 << (m+17*n))
    y = x
    for _ in range(m):
        assert y % 2 == 1
        y = (3*y+1)//2
    last_peak = 0
    for offset in offsets:
        assert 2 <= offset <= 17
        for i in range(20):
            assert y % 2 == (i != offset)
            if y % 2:
                y = (3*y+1)//2
            else:
                assert y > last_peak
                last_peak = y
                y //= 2
        assert y > last_peak
    assert (y << (m + 20*n)) >= x * 3**(m + 19*n)
    if m == 0:
        assert y**32 > x**51
    if m <= 100*n:
        assert y**29 > x**46
    return y


def encode(n, offsets):
    return sum(row(n, j)[a-2] for j, a in enumerate(offsets)) % (1 << (20*n))


def sums(rows, mask):
    if not rows:
        yield 0
        return
    for s in sums(rows[:-1], mask):
        for a in rows[-1]:
            yield (s + a) & mask


def find(n, count=False, fixed=False, m=0):
    """Meet two sums in a circular interval. A miss in the fast mode is inconclusive."""
    modulus = 1 << (20*n)
    mask = modulus-1
    lo, hi = 1 << (17*n-1), 1 << (17*n)
    unit = pow(3, -m, modulus)
    choices = [[(a*unit) & mask for a in row(n, j)] for j in range(n)]
    if fixed:
        choices[0] = choices[0][:1]
    if not count:
        # Keep about 2^(3n/2+1) sums on each side, spreading positions
        # across all blocks. Always validate the resulting word independently.
        take = min(4*n, 3*n + 3)
        for j in range(n):
            if fixed and j == 0:
                continue
            size = 1 << (take//n + (j < take % n))
            choices[j] = choices[j][::16//size]
    left, right = [], []
    for r in choices:
        if prod(map(len, left)) <= prod(map(len, right)):
            left.append(r)
        else:
            right.append(r)
    if prod(map(len, left)) > prod(map(len, right)):
        left, right = right, left
    table = sorted(sums(left, mask))
    total, example = 0, None
    for b in sums(right, mask):
        # Count shifted factors z=(x+1)/2^m in (lo,hi), splitting at zero.
        low, high = (lo+1-b) & mask, (hi-1-b) & mask
        i = bisect_left(table, low)
        j = bisect_left(table, high+1)
        matches = j-i + (len(table) if high < low else 0)
        if matches and example is None:
            z = (table[i % len(table)] + b) & mask
            x = (3**m * z - 1) & mask
            offsets, y = [], x
            for _ in range(n):
                for pos in range(20):
                    if y % 2 == 0:
                        offsets.append(pos)
                    y = y//2 if y%2 == 0 else (3*y+1)//2
            assert len(offsets) == n and encode(n, offsets) == x+1
            assert lo < z < hi and (not fixed or offsets[0] == 2)
            play((z << m)-1, offsets, m)
            example = offsets
            if not count:
                return None, example
        total += matches
    return (total if count else None), example


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+")
    parser.add_argument("--count", action="store_true", help="Exhaust both halves")
    parser.add_argument("--fixed", action="store_true", help="Require offset 2 in the first block")
    parser.add_argument("--lead", type=int, default=0, help="Number of preliminary odd steps")
    args = parser.parse_args()
    if args.lead < 0:
        parser.error("Use a nonnegative initial run")
    for n in args.n:
        if n < 1:
            parser.error("Use positive numbers of blocks")
        total, offsets = find(n, args.count, args.fixed, args.lead)
        print(n, total, offsets, flush=True)
