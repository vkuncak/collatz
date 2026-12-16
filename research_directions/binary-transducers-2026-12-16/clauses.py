"""Compare bounded CNF induction, two minimal DFAs and the product rule."""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from finite import build, quotient


def exhaustive(width, k):
    """Enumerate all legal subcubes, unions and inductive exclusions."""
    values = set(range(1 << width))
    bad = {x for x in values if x % 3 == 0}
    # No letters allowed at some position gives the empty excluded set.
    cubes = set()
    for letters in product((0, 1, None), repeat=width):
        c = frozenset(x for x in values
                      if all(d is None or (x >> i) & 1 == d
                             for i, d in enumerate(letters)))
        if c <= bad:
            cubes.add(c)
    assert cubes == {frozenset({x}) for x in bad}
    costs = {frozenset(): 0}
    for c in cubes:
        for a, cost in list(costs.items()):
            costs.setdefault(a | c, cost + 1)
    edges = []
    for x in values:
        y = x
        for _ in range(k):
            y = (3*y + 1 if y % 2 else y) // 2
        if y in values:
            edges.append((x, y))
    budget = {x: 1 << (width + 1) for x in values}
    for a, cost in costs.items():
        if all(y not in a or x in a for x, y in edges):
            for y in a:
                budget[y] = min(cost, budget[y])
    for b in range(width + 2):
        for y in values:
            keep = b == 0 or y % 3 != 0 or 0 < (y << (k*b)) < 1 << width
            assert (budget[y] > b) == keep, (width, k, b, y)
    return len(costs)


def machines(L):
    def high(q, bit):
        if q == 'all':
            return q
        typ, z = q
        if typ == 'mod':
            return ('mod', (2*z + bit) % 3)
        if bit:
            return 'all' if z == L else ('mod', 1)
        return ('empty', min(L, z+1))

    def low(q, bit):
        if q == 'empty' and not bit:
            return q
        r, z = (0, 0) if q == 'empty' else q
        r = (2*(r + bit)) % 3
        return (r, 0 if bit or r else min(L, z+1))

    yield ('empty', 0), high, lambda q: q == 'all' or (q[0] == 'mod' and q[1] != 0), L+5
    yield 'empty', low, lambda q: q != 'empty' and (q[0] != 0 or q[1] == L), L+4


if __name__ == '__main__':
    tests = sum(exhaustive(w, k) for w in range(6) for k in range(1, 8))
    print('unions tested across widths 0..5 and powers 1..7:', tests)
    for L in range(1, 65):
        for direction, (start, step, final, size) in enumerate(machines(L)):
            table = build(start, [0, 1], step)
            assert len(table) == quotient(table, final) == size
            for width in range(11):
                for x in range(1 << width):
                    q = start
                    for j in range(width):
                        bit = (x >> (j if direction else width-1-j)) & 1
                        q = table[q][bit]
                    assert final(q) == (x % 3 != 0 or 0 < x << L < 1 << width)
    print('both minimal DFAs checked for products 1..64, on all words through 10 bits')
