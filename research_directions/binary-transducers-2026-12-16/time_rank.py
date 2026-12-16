"""Rank versus time in exact shortcut paths. No sampling is needed.

Time and rank start at zero. At each deadline the input set is a block
of 2**k starts with positive high part. Parities are in time order.
"""

from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from stairs import signs


def tables(k, z):
    """Evaluate polynomials marking each rise by z."""
    up, down = [1], [1]
    pos, neg = [1], [1]
    for n in range(1, k+1):
        pos = [(a+z*b if 3**h > 1 << n else 0)
               for h, (a, b) in enumerate(zip(pos+[0], [0]+pos))]
        neg = [(a+z*b if 3**h < 1 << n else 0)
               for h, (a, b) in enumerate(zip(neg+[0], [0]+neg))]
        up.append(sum(pos))
        down.append(sum(neg))
    return up, down


def matrix(k, z):
    """Four independent signed words in the order L-, L+, R+, R-."""
    p, d = tables(k, z)
    result = [[sum(d[a]*p[i-a]*p[j-a]*d[k-i-j+a]
                   for a in range(max(0, i+j-k), min(i, j)+1))
               for j in range(k+1)] for i in range(k+1)]
    for i, row in enumerate(result):
        assert row[0] == p[i]*d[k-i]
        assert sum(row) == (1+z)**k
        for j, x in enumerate(row):
            assert x == result[j][i] == result[k-i][k-j]
    return result


def conditional(k):
    """One big integer per entry packs coefficients without any carries."""
    base = 1 << (k+1)
    m = matrix(k, base)
    for h in range(k+1):
        row = [[(x >> (h*(k+1))) % base for x in r] for r in m]
        assert all(sum(r) == comb(k, h) for r in row)
        yield row


def split(w):
    p, n = [], []
    h = 0
    for i, b in enumerate(reversed(w), 1):
        h += b
        (p if 3**h > 1 << i else n).append(b)
    return p, n   # stacks, with first letter at the end


def combine(pos, neg):
    h = sum(pos)+sum(neg)
    result = []
    for i in range(len(pos)+len(neg), 0, -1):
        t = (pos if 3**h > 1 << i else neg).pop()
        h -= t
        result.append(t)
    return tuple(result)


def exchange(word, i):
    a, b = split(word[:i])
    c, d = split(word[i:][::-1])
    left, right = combine(c, b), combine(a, d)
    return left+right[::-1], len(left)


def trajectory(k, x):
    ys, word = [x], []
    for _ in range(k):
        word.append(x % 2)
        x = (3*x+1 if x % 2 else x)//2
        ys.append(x)
    assert len(set(ys)) == k+1
    order = sorted(range(k+1), key=ys.__getitem__, reverse=True)
    rank = [None]*(k+1)
    for j, i in enumerate(order):
        rank[i] = j
    return tuple(word), rank


def check(k, a, c):
    actual = [[[0]*(k+1) for _ in range(k+1)] for _ in range(k+1)]
    paths = dict(trajectory(k, a*t+c) for t in range(1 << k))
    assert len(paths) == 1 << k
    for w, rank in paths.items():
        for i, j in enumerate(rank):
            v, b = exchange(w, i)
            assert b == j and paths[v][j] == i and sum(v) == sum(w)
            assert exchange(v, j) == (w, i)
            actual[sum(w)][i][j] += 1
    assert list(conditional(k)) == actual
    assert matrix(k, 1) == [[sum(t[i][j] for t in actual)
                             for j in range(k+1)] for i in range(k+1)]


if __name__ == '__main__':
    for k in range(13):
        check(k, 1, 1 << k)
        check(k, 27, (1 << k)+20)
    print('partner, order and rise-conditioned counts passed for k=0 through 12')
    print('time rows and rank columns, k=5')
    for row in matrix(5, 1):
        print(*row)
    for k in (16, 32, 64, 128, 256):
        p, q = tables(k, 1)
        old_p, old_q = signs(k)
        assert p == old_p and q == [sum(t) for t in old_q]
        counts = [p[i]*q[k-i] for i in range(k+1)]
        assert sum(counts) == 1 << k
        avg = sum(i*x for i, x in enumerate(counts))
        print('k, peak first, peak last, peak in second half, mean peak time',
              k, counts[0], counts[-1], sum(counts[k//2+1:]), avg/(1 << k))
    for h, row in enumerate(conditional(64)):
        if h in (32, 40, 41):
            print('h, total, peak first, peak last', h, sum(row[0]), row[0][0], row[-1][0])
