"""Independent check of the finite input to Multiplier.three_tests.

Use only Python integers. Store each nearby finite trajectory once, then
compare all hits on its list. Also check the two gap inequalities by
the closest powers of two on each side of each power of three.
Run with Python 3, without -O.
"""

from functools import lru_cache


N = 1024
M = 1024
BUDGET = 256


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


@lru_cache(maxsize=512)
def by_target(v):
    hits = {}
    h = 0
    for s in range(2 * BUDGET):
        hits.setdefault(v, []).append((s, h))
        h += v & 1
        v = step(v)
    return hits


def check_gaps():
    for k in range(N + 1):
        p = 3**k
        if p > 1:
            q = 1 << min(N, (p - 1).bit_length() - 1)
            assert p <= M * (p - q), (k, p, q)
        q = 1 << p.bit_length()
        if q <= 1 << N:
            assert p < M * (q - p), (k, p, q)


def check_starts():
    longest = (0, 0)
    near = cells = lookups = matches = 0
    for x in range(M * N):
        h, y = 0, x
        for n in range(1, BUDGET + 1):
            cells += 1
            h += y & 1
            y = step(y)
            if y <= x:
                longest = max(longest, (n, x))
                break

            e = n - h
            if M * e <= x:
                continue

            near += 1
            for v in range(max(x + 1 - e, 0), x + e):
                lookups += 1
                for s, a in by_target(v).get(y, ()):
                    if s >= 2 * n or a > h:
                        continue
                    matches += 1
                    original, other = 3**h << s, 3**a << n
                    if v <= x:
                        assert original <= other, (x, n, v, s, h, a, y)
                    else:
                        assert other <= original, (x, n, v, s, h, a, y)
        else:
            raise AssertionError(("no return", x))
    print("starts", M * N)
    print("shortcut steps on those rows", cells)
    print("longest time to first return, largest start attaining it", longest)
    print("endpoints needing nearby checks", near)
    print("nearby rows queried, without duplicates per endpoint", lookups)
    print("matches including the visit itself and repeated arrivals", matches)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    check_gaps()
    check_starts()
