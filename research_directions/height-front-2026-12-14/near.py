"""Check both multiplicities and distinct counts near the maximum."""

from collections import Counter
from math import comb

from central import step, program


def check(t, b):
    m = t - 1
    N = b * 2**t
    mult = Counter()
    first = {}
    top = []
    for x in range(N):
        y = x
        f = 0
        for i in range(t + 1):
            mult[y] += 1
            first[y] = min(i, first.get(y, t + 1))
            if y >= b:
                h = 0
                a = y // b
                while a >= 3:
                    a //= 3
                    h += 1
                assert t - i + 3*f < 3*(t - h)
                if b == 1 and h == m:
                    top.append((x, i, y))
            f += (y % 2 == 0)
            y = step(y)
    if b == 1:
        assert top == [(N-1, i, 3**i*2**(t-i)-1) for i in range(t-2, t+1)]
        assert sorted(first)[-4] == 3**m-1
    affine = Counter()
    for i, q, r, _ in program(t):
        affine.update(range(r, q * b * 2**(t-i), q))
    assert affine == mult

    counts = {}
    for h in range(m + 1):
        height = b * 3**h
        hits = [j for y, j in first.items() if y >= height]
        H = len(hits)
        C = comb(m, h)
        lower, rem = divmod(b * max(0, 3*h+1-2*m) * C, h+1)
        assert rem == 0 and lower <= H
        cover = sum(b*2**(l+1)*comb(m-l, s)
                    for l in range(m+1) for s in range(m-l+1)
                    if 2**(l+1)*3**s > 3**h)
        assert H <= 2*cover
        if 4*h >= 3*m:
            assert 3*H >= b*C
        counts[h] = (lower, H, min(hits), hits.count(t))
    return counts


if __name__ == "__main__":
    for t in range(2, 11):
        for b in range(1, 5):
            check(t, b)
    print("All multiplicities, cutoffs and windows passed for t=2..10 and b=1..4")
    print("b=1    counts above or at 3^(t-d)     detail for d=2")
    print(" t      d=1      d=2      d=3    guaranteed   earliest   new at t")
    for t in (4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16):
        counts = check(t, 1)
        lower, high, first, last = counts[t-2]
        print(f"{t:2} {counts[t-1][1]:8} {high:8} {counts[t-3][1]:8}"
              f" {lower:13} {first:10} {last:10}")
