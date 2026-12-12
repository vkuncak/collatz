"""Exact polynomial and first-descent checks for LAW.md, standard library only."""
from collections import Counter
from fractions import Fraction
from functools import cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

UNITS = tuple(r for r in range(27) if r % 3)
TARGET = 20
DEGREES = (1, 2, 3, 4, 7, 10)


def moves(r):
    # Return (successor, number of even steps, number of odd steps).
    return ((14*r % 27, 1, 0), (14*(3*r + 1) % 27, 0, 1))


def determinant(vertices):
    """det(I-M) in Z[u,v] by sparse Leibniz expansion, exponents as keys."""
    index = {r: i for i, r in enumerate(vertices)}
    rows = [[(i, 0, 0, 1)] +
            [(index[s], e, o, -1) for s, e, o in moves(r) if s in index]
            for i, r in enumerate(vertices)]

    @cache
    def solve(mask):
        i = mask.bit_count()
        if i == len(rows):
            return {(0, 0): 1}
        result = Counter()
        for j, e, o, sign in rows[i]:
            if mask & (1 << j):
                continue
            # Each earlier column greater than j makes one inversion.
            if (mask >> (j+1)).bit_count() % 2:
                sign = -sign
            for (a, b), n in solve(mask | (1 << j)).items():
                result[a+e, b+o] += sign*n
        return {p: n for p, n in result.items() if n}

    return solve(0)


def identities():
    full = {(0, 0): 1, (18, 0): -1, **{(j, 1): -1 for j in range(18)}}
    core = {(0, 0): 1, **{(j, 1): -1 for j in DEGREES}}
    killed = core | {(e, o+1): -n for (e, o), n in core.items()}
    assert determinant(UNITS) == full
    assert determinant(tuple(r for r in UNITS if r != TARGET)) == killed
    assert determinant(tuple(r for r in UNITS if r not in (TARGET, 13, 26))) == core

    def B(z):
        return sum(z**(j+1) for j in DEGREES)

    assert B(Fraction(643578100494, 10**12)) < 1 < B(Fraction(643578100495, 10**12))
    half = Fraction(1, 2)
    mean = sum(half**j for j in range(18)) / ((1-half)*(1-B(half)))
    assert mean == Fraction(262143, 34528)
    print("Three bivariate determinants and the dominant root bracket verified.")
    print("Mean gap", mean, "mean odd and even counts", mean/2)


def descent():
    depth = 256
    active = Counter({(TARGET, 0): 1})
    down = up = 0
    counts = []
    for t in range(1, depth+1):
        # Lift all stopped prefixes to the current binary precision.
        down *= 2
        up *= 2
        new = Counter()
        hit = 0
        for (r, q), n in active.items():
            for s, _, b in moves(r):
                if s != TARGET:
                    new[s, q+b] += n
                else:
                    hit += n
                    if 3**(q+b) < 2**t:
                        down += n
                    else:
                        up += n
        active = new
        assert down + up + sum(active.values()) == 2**t
        counts.append(hit)
    assert counts[:9] == [0, 0, 1, 2, 4, 8, 13, 21, 35]
    scale = 10**27
    lo = 661332742116731024350313932
    assert lo*2**depth < scale*down
    assert scale*(down + sum(active.values())) < (lo+1)*2**depth
    print("First-return counts, depths 1-9", counts[:9])
    print(f"Descent density lies strictly between {lo}/{scale} and {lo+1}/{scale}.")
    print("Unresolved mass at depth", depth, Fraction(sum(active.values()), 2**depth))


if __name__ == "__main__":
    identities()
    descent()
