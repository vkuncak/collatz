"""Regenerate the small counts, compare a direct inversion and check every certificate."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

from blocks import encode, find, play


def invert(offsets):
    """Independent inverse computation, one parity at a time in reverse."""
    r, modulus = 0, 1
    for i in reversed(offsets):
        for p in reversed(range(20)):
            modulus *= 2
            r = 2*r if i == p else (2*r-1)*pow(3, -1, modulus) % modulus
    return (r + 1) % modulus


def direct(n):
    q = 1 << (20*n)
    lo = 1 << (17*n-1)
    a = [0, 1, 3, 7, 53]
    units = [pow(3, -m, q) for m in a]
    got = [[0, 0] for _ in a]
    seen = set()
    for offsets in product(range(2, 18), repeat=n):
        r = invert(offsets)
        assert r not in seen and r == encode(n, offsets)
        seen.add(r)
        for pair, unit in zip(got, units):
            if lo < unit*r % q < 2*lo:
                pair[0] += 1
                pair[1] += int(offsets[0] == 2)
    for m, pair in zip(a, got):
        for fixed in [False, True]:
            assert pair[fixed] == find(n, True, fixed, m)[0]


def collisions(n):
    q = 1 << (20*n)
    values = [invert((2,)+w) for w in product(range(2, 18), repeat=n-1)]
    counts = Counter()
    for j in range(1, 513):
        counts.update(j*r % q for r in values)
        if j & (j-1) == 0:
            assert max(counts.values())**5 <= 32**5*j


def window():
    # For n=1 the claimed window is a complete period of the multipliers.
    q = 1 << 20
    start = z = invert((2,))
    inv = pow(3, -1, q)
    hits = 0
    for m in range(q//4):
        assert (m % (q//16) == 0) == (z == start)
        hits += 2**16 < z < 2**17
        z = z*inv % q
    assert start == z and hits == 16384 >= 2**11
    for n in range(1, 21):
        L = 1 << (10*n)
        B = L//4
        for base in (3, pow(3, -1, L**2)):
            u, r = divmod(pow(base, B, L**2)-1, L)
            assert not r and u % 2
            for a in (0, 1, 2, 17, (1 << (3*n+7))-2):
                assert pow(base, B*a, L**2) == (1+L*(a*u)) % (L**2)


if __name__ == "__main__":
    assert 2**84 < 3**53
    assert 84*29*119 > 53*(29*120+17*117)
    assert 84*32*19 > 53*(32*20+19*17)
    examples = json.loads(Path(__file__).with_name("examples.json").read_text())
    for n in range(1, 15):
        row = examples[str(n)]
        offsets = row["offsets"]
        x = int(row["x"])
        assert len(offsets) == n and encode(n, offsets) == invert(offsets) == x+1
        assert play(x, offsets) == int(row["y"])
    print("14 shifted codes, inverse residues, forward orbits and integer power tests passed.")
    for n in range(1, 5):
        direct(n)
    for n in range(1, 4):
        collisions(n)
    print("Direct scans and collision spot checks passed.")
    window()
    print("16384 first-window hits at n=1. Forward and inverse stride checks passed.")
    print("blocks   all offsets   first offset 2   first successful m with first offset 2")
    for n in range(1, 11):
        full = find(n, True)[0]
        fixed = find(n, True, True)[0]
        first_m = 0 if fixed else next(m for m in range(1, 100*n+1) if find(n, True, True, m)[0])
        print(f"{n:6} {full:13} {fixed:16} {first_m:42}")
