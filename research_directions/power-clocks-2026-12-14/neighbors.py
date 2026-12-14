"""Certified rational enclosures from finite sets of matched and unresolved pairs.

Use both possible next parities of the lower-slope row. The integer
weight of a state is the sum of the *smaller* 9^h of the input pairs.
The denominator is 10^n. Discarded states have future matched weight
between zero and their entire present weight. No sampled inputs.
"""

from collections import defaultdict


def step(s, b):
    """Children of the relation high = 3^s * low + b.

    The labels high and low refer to the two slopes. At equal slopes
    take the absolute difference. The third component is the factor
    by which the smaller weight is multiplied.
    """
    if b % 2 == 0:
        return (s, b // 2, 1), (s, (3*b + 1 - 3**s) // 2, 9)
    if s == 0:
        return (1, (3*b + 1) // 2, 1), (1, (1 - 3*b) // 2, 1)
    return (s + 1, (3*b + 1) // 2, 1), (s - 1, (b - 3**(s-1)) // 2, 9)


def enclosures(d, steps, cap=None):
    frontier = {(0, d): 1} if d else {}
    matched = int(d == 0)
    discarded = 0
    for n in range(steps + 1):
        remaining = sum(frontier.values())
        yield matched, matched + remaining + discarded, discarded
        if n == steps:
            break
        children = defaultdict(int)
        matched *= 10
        discarded *= 10
        for (s, b), w in frontier.items():
            for r, a, factor in step(s, b):
                if r == 0:
                    a = abs(a)
                if r == a == 0:
                    matched += factor*w
                else:
                    children[r, a] += factor*w
        if cap and len(children) > cap:
            keep = sorted(children.items(), key=lambda pair: (-pair[1], pair[0]))[:cap]
            discarded += sum(children.values()) - sum(w for _, w in keep)
            frontier = dict(keep)
        else:
            frontier = children


def actual(n, x):
    h = 0
    for _ in range(n):
        if x % 2:
            x = 3*x + 1
            h += 1
        x //= 2
    return x, h


def small_check():
    for n in range(12):
        rows = [actual(n, x) for x in range(2**n + 17)]
        for d in range(18):
            matches = overlap = affinity = 0
            for x in range(2**n):
                y, h = rows[x]
                z, g = rows[x+d]
                if (y, h) == (z, g):
                    matches += 9**h
                overlap += 9**min(h, g)
                affinity += 3**(h+g)
            assert (matches, overlap, 0) == list(enclosures(d, n))[-1]
            a, b, _ = list(enclosures(d, n, cap=10))[-1]
            assert a <= matches <= overlap <= b
            assert b <= 10**n and overlap <= affinity
            if n == 3 and d == 1:
                assert (matches, overlap, affinity) == (9, 128, 396)
    print("Direct comparisons passed at n = 0..11, d = 0..17, with and without a cap.")


def decimal(integer, places=6):
    base = 10**places
    return f"{integer // base}.{integer % base:0{places}d}"


def show(d, steps, cap, at):
    prev_lo, prev_hi = 0, 1
    for n, (lo, hi, discarded) in enumerate(enclosures(d, steps, cap)):
        assert 10*prev_lo <= lo <= hi <= 10*prev_hi
        prev_lo, prev_hi = lo, hi
        if n not in at:
            continue
        den = 10**n
        a = lo * 10**6 // den
        b = (hi * 10**6 + den - 1) // den
        lost = (discarded * 10**6 + den - 1) // den
        print(f"{d:4} {n:4}   {decimal(a)}   {decimal(b)}   {decimal(lost)}")


if __name__ == "__main__":
    small_check()
    print("Bounds on the LIMIT. At most 2000 unresolved states retained at each step.")
    print("Rounding is outward. The discarded mass is included in the upper bound.")
    print(" gap step      lower      upper    dropped <=")
    for d in [1, 2, 3, 4, 5, 8, 16]:
        show(d, 64, 2000, {3, 8, 16, 32, 48, 64} if d == 1 else {64})
