#!/usr/bin/env python3
"""Exact finite calculations for SPARSE.md. Run with Python 3.9 or later."""

from functools import cache, reduce
from operator import and_, or_


def check(ok):
    if not ok:
        raise AssertionError("certificate failed")


RESIDUE = [20 * 2**i % 27 for i in range(18)]
INDEX = {r: i for i, r in enumerate(RESIDUE)}
EVERY = (0, 2, 6, 8, 12, 14)
CHOSEN = (6, 8, 12, 14)
STATES = (6, 9, 10, 11, 12)
HEIGHT = {0: 0, 6: 0, 9: 1, 10: 0, 11: 1, 12: 0}
M = 27 * 3**8
W = 2**20


def odd_step(v, j):
    e = j - INDEX[v % 27] + 1
    z, rem = divmod((v << e) - 1, 3)
    check(e >= 1 and rem == 0 and z % 2 == 1 and z % 3 != 0)
    return z, e


@cache
def full_count(v, k):
    """All odd first predecessors of v with exactly k odd inputs."""
    total = 0
    i = INDEX[v % 27]
    for j in EVERY:
        if j >= i:
            z, _ = odd_step(v, j)
            if z % 27 == 20:
                total += int(k == 1)
            elif k > 1:
                total += full_count(z % (27 * 3**(k - 1)), k - 1)
    return total


def rounds(v):
    """A pair (z,e) per permitted branch. The symbol z=0 denotes success."""
    i = INDEX[v % 27]
    check(i in STATES)
    for j in CHOSEN:
        if j >= i:
            z, e = odd_step(v, j)
            p = INDEX[z % 27]
            if p == 0:
                check(j == 8)
                z = 0
            elif p > 14:
                continue
            else:
                d = max(0, 6 - p)
                z <<= d
                e += d
                p += d
                check(p in STATES)
            check(1 <= e <= 11 and e + HEIGHT[p] - HEIGHT[i] >= 2)
            yield z, e


@cache
def path_counts(v, k):
    """Count exact k-round successes and returns to index 6."""
    if not k:
        return 0, int(v % 27 == RESIDUE[6])
    finishes = loops = 0
    for z, _ in rounds(v):
        if z:
            a, b = path_counts(z % (27 * 3**(k - 1)), k - 1)
            finishes += a
            loops += b
        else:
            finishes += int(k == 1)
    return finishes, loops


@cache
def durations(v, k):
    """Set of possible step counts to return to index 6 in k rounds."""
    if not k:
        return {0} if v % 27 == RESIDUE[6] else set()
    return {e + t for z, e in rounds(v) if z
            for t in durations(z % (27 * 3**(k - 1)), k - 1)}


def small_checks():
    check(len(INDEX) == 18)
    check(tuple(j for j, r in enumerate(RESIDUE) if r % 9 in (2, 8)) == EVERY)
    for k, (least, witness) in enumerate(
            [(0, 20), (0, 47), (0, 155), (0, 209), (0, 1613),
             (1, 12386), (2, 14060)], 1):
        counts = [full_count(v, k) for v in range(20, 27 * 3**k, 27)]
        check(min(counts) == full_count(witness, k) == least)
        check(5 * sum(counts) == (5 if k == 1 else 6**k + 4))
    print("Full-tree minima for k = 1,...,7: 0 0 0 0 0 1 2")

    for v in range(RESIDUE[6], 27 * 9, 27):
        check(durations(v, 1) or durations(v, 2))
    for k, least in [(8, 1), (9, 4)]:
        pairs = [path_counts(v, k) for v in range(RESIDUE[6], 27 * 3**k, 27)]
        check(min(a for a, b in pairs) == least)
        if k == 8:
            check(min(b for a, b in pairs) == 18)
    print("Index 6: short returns, 8/9-round finishes, 18 eight-round returns")

    sets = [sorted(durations(v, 8)) for v in range(RESIDUE[6], M, 27)]
    check(max(s[0] for s in sets) == 34)
    check(min(s[-1] for s in sets) == 45)
    check(max(b - a for s in sets for a, b in zip(s, s[1:])) == 11)
    print("Eight-round return durations: latest minimum 34, earliest maximum 45, gap 11")
    full_count.cache_clear()
    path_counts.cache_clear()
    durations.cache_clear()


def graph():
    values = [v for i in STATES for v in range(RESIDUE[i], M, 27)]
    ids = {v: u for u, v in enumerate(values)}
    # A terminal child has index -1, the last entry of the augmented arrays.
    groups = [[[(ids[z % M] if z else -1, e) for z, e in rounds(v + d * M)]
               for d in range(3)] for v in values]
    check(len(groups) == 32805)
    check(all(g for row in groups for g in row))
    return groups


def time_checks(groups):
    # Bit n certifies a completion of n shortcut steps.  An exact-round
    # computation resets the terminal bit after the very first iteration.
    for exact, limit in [(False, 17), (True, 29)]:
        old = [0] * len(groups) + [1]
        for k in range(1, limit + 1):
            old = [reduce(and_, (reduce(or_, (old[c] << e for c, e in g))
                                 for g in row)) for row in groups] + [int(not exact)]
            if exact and k >= 22:
                common = reduce(and_, old[:3**8])
                check(all((common >> n) & 1 for n in range(5*k, 11*k//2 + 1)))
        if not exact:
            common = reduce(and_, old[:3**8])
            check(all((common >> n) & 1 for n in range(64, 89)))
    print("Uniform durations 64..88 and exact-round windows for k = 22,...,29")


def weight(e):
    # Integer floor of W * (3/2**e)**(3/10).
    def fits(x):
        return (x**10 << (3 * e)) <= 27 * W**10

    a = 0
    for i in range(21, -1, -1):
        if fits(a + (1 << i)):
            a += 1 << i
    check(fits(a) and not fits(a + 1))
    return a


def potential(groups):
    weights = [0] + [weight(e) for e in range(1, 12)]
    ops = [[[(c, weights[e]) for c, e in g if c >= 0] for g in row]
           for row in groups]
    q = [W] * 3**8 + [0] * (len(groups) - 3**8)
    for _ in range(120):
        q = [max(x, min(sum(w * q[c] for c, w in g) for g in row) // W)
             for x, row in zip(q, ops)]

    # The proof only uses the following checks on the final potential.
    check(min(q[:3**8]) >= W and min(q) >= 0)
    check(max(q) == 16243448 < 16 * W)
    check(sum(x > 0 for x in q) == 31781)
    for x, row in zip(q, groups):
        for g in row:
            check(W * x <= sum(q[c] * weights[e] for c, e in g if c >= 0))
    print("Potential: 31781 positive entries, maximum 16243448 < 16W")
    return q


def completion(groups, q):
    # Infinity signifies no certified completion. Only comparisons and
    # additions by finite integers involve it.
    inf = float('inf')
    cost = [inf] * len(groups) + [0]
    check(3**100 > 2**158)
    for _ in range(14):
        cost = [max(min(cost[c] + 100 * e - 158 for c, e in g) for g in row)
                for row in groups] + [0]
    check(max(t for t, x in zip(cost, q) if x > 0) == 3888)
    print("Completion: cost at most 3888 within 14 rounds for all positive states")


if __name__ == "__main__":
    small_checks()
    groups = graph()
    time_checks(groups)
    completion(groups, potential(groups))
