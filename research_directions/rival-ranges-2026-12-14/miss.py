"""Reproduce the small dyadic experiments and the depth-57 certificate."""

from collections import Counter

def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def direct(k):
    """At each true first date, any predicting path must arrive that day."""
    N = 1 << k
    seen = set()
    rows = [(x, 1) for x in range(N)]
    misses = Counter()
    for n in range(256):
        first, predicted = {}, set()
        for x, (y, p) in enumerate(rows):
            if y in seen:
                continue
            first.setdefault(y, x)
            if 2**n*y < N*p:
                predicted.add(y)
        if not first:
            return n, misses
        misses.update(N-first[y] for y in first.keys()-predicted)
        seen.update(first)
        rows = [(step(x), p*3 if x % 2 else p) for x, p in rows]
    raise AssertionError("No empty layer within the chosen limit")


def candidate(k, distance):
    """Screen only a proposed row. A hit here may still be predicted by a rival."""
    N = 1 << k
    x = N-distance
    p = 1
    for n in range(1, 101):
        p *= 3 if x % 2 else 1
        x = step(x)
        if x < N:
            return None
        if 2**n*x >= N*p:
            return n, x, p
    return None


def check(k, distance, visit_budget):
    n, y, cap = candidate(k, distance)
    N = 1 << k
    calls = 0

    def upper(i, z, b):
        nonlocal calls
        calls += 1
        if calls > visit_budget:
            raise RuntimeError("Pruning budget exhausted")
        if i == 0:
            return 1 <= b
        if 3**i <= b:
            return True
        return (2**i <= b and upper(i-1, 2*z, b)
                and (z % 3 != 2 or upper(i-1, (2*z-1)//3, b//3)))

    assert upper(n, y, cap)
    assert 2**n*y//cap == N
    hits = []
    for x in range(N-n//3, N):
        z = x
        for i in range(n+1):
            if z == y:
                hits.append((x, i))
            z = step(z)
    assert hits == [(N-distance, n)]
    print("deadline, height, profile", n, y, cap)
    print("recursive calls", calls)
    print("predicted least start", N)
    print("visits within the strip", hits)


if __name__ == "__main__":
    print("bits, first empty layer, misses by distance of first row from cutoff")
    for k in range(1, 14):
        end, misses = direct(k)
        print(k, end, dict(misses))
    check(46, 5, 40000)
