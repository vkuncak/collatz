"""Exact small tables, plus a parity search in very large binary bands.

Use Python 3.10 or later. Only the standard library is needed. The search
is exponential in general. At fixed fall budget the prefix search uses
sum(comb(k-1, j) for j in range(b+1)) starts instead of 2**(k-1).
"""
import argparse
from math import comb


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def tick(x):
    z = x + 1
    a = (z & -z).bit_length() - 1
    return a+1, (3**a * (z >> a)) // 2


def peak(x, b):
    """Height and time just BEFORE fall b+1. No stopping at one."""
    y, t = x, 0
    for _ in range(b+1):
        cost, y = tick(y)
        t += cost
    return 2*y, t-1, x


def prefix_starts(k, b):
    """All k-bit inputs with at most b even inputs in the first k-1 steps.

    Put p_i at the zero-based position of fall i, numbering falls from
    zero. Then p_i-i rises precede it. The correction to the start,
    normalized by the odd multiplier, is 2**p_i / 3**(p_i-i).
    """
    q = 1 << (k-1)
    inv = [pow(3, -a, q) for a in range(k)]

    def visit(pos, i, r):
        yield q + r % q
        if i < b:
            for p in range(pos, k-1):
                yield from visit(p+1, i+1, r - (inv[p-i] << p))

    yield from visit(0, 0, -1)


def search(k, b):
    if not (0 <= b <= k-3):
        raise ValueError("The two-time rule here requires 0 <= b <= k-3")
    count = 0
    best = latest = (-1, -1, -1)
    for x in prefix_starts(k, b):
        v, t, _ = peak(x, b)
        count += 1
        best = max(best, (v, t, x))
        latest = max(latest, (t, v, x))
    assert count == sum(comb(k-1, j) for j in range(b+1))
    assert latest[0] >= k+b and 0 <= latest[0]-best[1] <= 1
    return best, latest, count


def replay(k, b):
    """Independent unpruned loop, using only individual T steps."""
    best = latest = (-1, -1, -1)
    for x in range(1 << (k-1), 1 << k):
        y, t, e = x, 0, 0
        while y % 2 or e < b:
            e += 1 - y % 2
            y = shortcut(y)
            t += 1
        best = max(best, (y, t, x))
        latest = max(latest, (t, y, x))
    return best, latest


def index_path(i, depth):
    """Use section values throughout, including the terminal value one."""
    x, t, b = 27*i+20, 0, 0
    for _ in range(depth):
        while True:
            b += 1-x%2
            x = shortcut(x)
            t += 1
            if x == 1 or x % 27 == 20:
                break
    return x//27, i, t, b


def check():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    for k in range(3, 13):
        for b in range(k-2):
            assert search(k, b)[:2] == replay(k, b)
            starts = set(prefix_starts(k, b))
            for x in range(1 << (k-1), 1 << k):
                y, e = x, 0
                for _ in range(k-1):
                    e += 1 - y%2
                    y = shortcut(y)
                assert (x in starts) == (e <= b)
    for b in range(5):
        assert search(17, b)[:2] == replay(17, b)
    assert max(index_path(i, 2) for i in range(16, 32)) == (98, 30, 11, 3)
    print("Checked all eligible pairs through 12 bits and budgets 0..4 at 17 bits.")
    print("k b starts_checked P_b time start S_b height_at_S start_at_S")
    for k, limit in [(5, 2), (9, 3), (17, 4), (32, 5), (64, 3), (128, 2), (256, 1)]:
        for b in range(limit+1):
            best, latest, count = search(k, b)
            print(k, b, count, *best, *latest)
    print("index_bits depth M_F index elapsed_time falls")
    for k in (5, 8, 12):
        for j in range(1, 5):
            print(k, j, *max(index_path(i, j) for i in range(1 << (k-1), 1 << k)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--band", nargs=2, type=int, metavar=("K", "B"))
    args = parser.parse_args()
    if args.band is None:
        check()
    else:
        best, latest, count = search(*args.band)
        print(*args.band, count, *best, *latest)
