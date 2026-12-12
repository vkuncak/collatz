"""Verify the five joint states and the exact density of im(P^3)."""
from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def children(y, active):
    for a in (1, 2, 4) if active else (1, 2):
        if (4*y-a) % 3 == 0:
            v = (4*y-a)//3
            if v % 3:
                yield v, a > 1


def done(y, active):
    return active and y % 9 == 7


def group(y, active):
    r = y % 9
    assert r % 3 and not done(y, active)
    if r == 1:
        return "A"
    if r == 2 or (r == 4 and not active):
        return "B"
    if r == 8:
        return "C"
    return "D" if r == 4 else "X"


ROWS = dict(A="ABX", B="BCX", C="ADS", D="DES", E="BCE", X="XXX", S="SSS")


def joint(candidates):
    """Drop dead paths, accept any success, preserve consecutive siblings."""
    if any(done(y, e) for y, e in candidates):
        return "S"
    live = sorted((y, e) for y, e in candidates if group(y, e) != "X")
    if not live:
        return "X"
    if len(live) == 1:
        return group(*live[0])
    assert len(live) == 2
    (low, _), (high, _) = live
    assert high == low + 1 and low % 9 == 1
    return "E"


def check_rows():
    for e in (False, True):
        cases = [[(y, e)] for y in (1, 2, 4, 5, 7, 8) if not done(y, e)]
        cases += [[(1, e), (2, f)] for f in (False, True)]
        for case in cases:
            key = joint(case)
            row = sorted(joint([child for y, flag in case
                                for child in children(y+9*i, flag)])
                         for i in range(3))
            assert "".join(row) == ROWS[key]
    nums = dict(A=3, B=6, C=12, D=14, E=9, X=0, S=19)
    for k, row in ROWS.items():
        assert sum(nums[v] for v in row) == 3*nums[k]
        if k not in "XS":
            assert sum(v in "XS" for u in row for v in ROWS[u]) >= 2
    assert Q(nums["C"], 19*4) == Q(3, 19)
    t = Q(1, 4)
    values = dict(A=4, B=12, C=36, D=39, E=16, X=0, S=101)
    for k, row in ROWS.items():
        if k not in "XS":
            assert values[k] == t*sum(values[v] for v in row)
    assert Q(8, 9)*Q(values["C"], 101) == Q(32, 101)


def probe(y, active, depth):
    """Return 1 for found, -1 for excluded, 0 for unresolved."""
    if done(y, active):
        return 1
    if depth == 0:
        return 0
    best = -1
    for v, b in children(y, active):
        status = probe(v, b, depth-1)
        if status == 1:
            return 1
        if status == 0:
            best = 0
    return best


def refine(depth):
    modulus = 1
    won = 0
    counts = Counter("C")
    frontier = [0]
    for j in range(1, depth + 1):
        won *= 3
        next_layer = []
        for key in frontier:
            for i in range(3):
                z = key + modulus*i
                result = probe(9*z - 1, False, j)
                if result == 1:
                    won += 1
                elif result == 0:
                    next_layer.append(z)
        frontier = next_layer
        modulus *= 3
        updated = Counter()
        for k, value in counts.items():
            for v in ROWS[k]:
                updated[v] += value
        counts = updated
        assert won == counts["S"]
    return won, len(frontier)


if __name__ == "__main__":
    check_rows()
    assert all(probe(9*z-1, False, 3) == -1 for z in (4, 13, 22))
    assert probe(9*28-1, False, 4) == 1
    assert refine(12) == (331500, 11169)
    print("Five joint states verified. Exact density of im(P^3) = 3/19.")
    print("Exact density of least three-step sources = 32/101.")
    print("Accepted classes agree with direct inverse search through depth 12.")
