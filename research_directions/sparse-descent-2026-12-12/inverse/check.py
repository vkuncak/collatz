#!/usr/bin/env python3
"""Finite certificates for the merge bound and the four-halving obstruction."""

from fractions import Fraction as Q
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CRITICAL = {35, 224, 278, 548, 710, 764, 953, 1007, 1736, 1763, 2006}
W = (0, 204719104, 818876416, 0, 53493568, 201576256, 0, 12794944,
     213974272, 0, 806305024, 251919616, 0, 2580372889, 51179776,
     0, 50394064, 3225210832, 0, 62979904, 3225220096, 0, 806302708,
     15744976, 0, 3936244, 10321491556)


def table(h):
    """For each unit r modulo 27*3^h return (a,b,w) giving (a*v+b)/3^h."""
    if h == 0:
        return {r: (2**e, 0, 'E'*e) for r in range(27) if r % 3
                for e in range(18) if r*2**e % 27 == 20}
    parent = table(h-1)
    p = 3**(h+2)
    out = {}
    for r in range(3*p):
        if r % 3 == 0:
            continue
        a, b, w = parent[r % p]
        best = (3*a, 3*b, w)
        for e in range(18):
            q, rem = divmod(2**(e+1)*r - 1, 3)
            if rem or q % 3 == 0:
                continue
            c, d, s = parent[q % p]
            best = min(best, (c*2**(e+1), 3*d-c, 'E'*e + 'O' + s))
        out[r] = best
    return out


def policies():
    """Five forward bits, least slope with least intercept as tiebreaker."""
    tab = table(4)
    assert len(tab) == 1458
    for r in tab:
        for bits in range(32):
            u, a, b = r, 1, 0
            candidates = []
            for t in range(6):
                c, d, word = tab[u]
                candidates.append((c*a*2**(5-t), (c*b + 2**t*d)*2**(5-t), t, word))
                bit = (bits >> t) % 2
                u = (3**bit*u + bit) * 1094 % 2187
                a, b = a*3**bit, b*3**bit + 2**t*bit
            yield r, bits, min(candidates)


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def certify():
    D = 81*32
    equality, remaining = set(), set()
    total = 0
    for r, bits, (a, b, time, word) in policies():
        total += 1
        # Replay both arms at two values one joint period apart.
        assert word.count('O') <= 4 and len(word) <= 11
        u = next(r + 2187*i for i in range(32) if code(r+2187*i) == bits)
        for x in (u, u + 2187*32):
            v = x
            for _ in range(time):
                v = T(v)
            for letter in word:
                if letter == 'O':
                    assert v % 3 == 2
                    v = (2*v-1)//3
                else:
                    v *= 2
            assert v > 0 and v % 27 == 20 and D*v == a*x + b
        assert a <= 48*D and a + b <= 74*D
        if a == 48*D:
            equality.add((r, bits, b, time, word))
        else:
            assert 3*a <= 128*D
        if 32*r % 27 == 20:
            assert a < 32*D and (a-32*D)*r+b < 0
        if 16*r % 27 == 20 and bits % 2 and (a-16*D)*r+b >= 0:
            remaining.add((r, bits))
    assert equality == {(1504, n, 26*D, 2, 'EEEEOE') for n in (15, 31)}
    assert remaining == {(r, n) for r in CRITICAL for n in (15, 31)}
    print("Forward/inverse policies", total, "critical slopes", len(equality))
    print("Four halvings. Remaining residues mod 2187", *sorted(CRITICAL))


def code(x):
    bits = 0
    for j in range(5):
        bits += (x % 2) << j
        x = T(x)
    return bits


def centers():
    """Absolute values obtained from -1 by inverse words with e doublings."""
    e, row = 0, {1}
    while True:
        yield e, row
        row = {2*c for c in row}
        for c in list(row):
            while c % 3 == 1:  # c>=2, each update strictly decreases c
                c = (2*c+1)//3
                row.add(c)
        e += 1


def anchor(a, gain, offset):
    # The dictionary contains all visits before reaching 1, including
    # those on trajectories that started outside a prospective cycle.
    seen = {}
    for y in range(20, gain*(a+1), 27):
        n, i = y, 0
        while n != 1:
            assert i < 10000
            if n >= a:
                seen.setdefault(n, set()).add((y, i))
            i += 1
            n = T(n)
    matches, deficit = set(), set()
    for e, row in centers():
        if 2**e*a > max(seen) and e >= 6:
            break
        for c in row:
            v = 2**e*(a+1) - c
            for y, i in seen.get(v, ()):
                matches.add((e, c, y, i))
            # Fewer odd inversions than forward odds. Large slopes are safe.
            if e >= 6:
                continue
            for r in range(1, 11):
                rho = Q(2**e * 3**r, 2**r)
                if rho > gain:
                    assert (rho-gain)*a > offset
                    continue
                if (rho.numerator*pow(rho.denominator, -1, 27)*(a+1)-c) % 27 == 20:
                    deficit.add((e, r, c, rho, rho-c))
    if gain == 16:
        assert matches == {(e, 2**e, 16*a, 4-e) for e in range(5)}
        assert not deficit
    else:
        assert not matches
        assert deficit == {(5, 1, 22, 48, 26)}
    print("Anchor", a, "maximum visited", max(seen), "matches", len(matches),
          "shorter odd arms", len(deficit))


def density():
    for i, w in enumerate(W):
        odd = sum(W[j] for j in range(27) if (3*j+1-2*i) % 27 == 0)
        assert (w > 0) == (i % 3 != 0)
        assert 4*w == W[2*i % 27] + 3*odd
    depth, last = 36, 75
    assert (225 << last)//3**depth == 56632668
    assert 3**depth * 56632669 < 2**63 * 2**depth
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "cut"
        run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
             str(HERE / "cut.cpp"), "-o", str(exe)], check=True)
        rows = [list(map(int, line.split())) for line in
                check_output([str(exe)], text=True).splitlines()]
    assert [r[0] for r in rows] == list(range(depth, last+1))
    total = Q(0)
    for e, *counts in rows:
        assert len(counts) == 27
        total += Q(sum(n*w for n, w in zip(counts, W)), W[20])*Q(16*3**depth, 2**e)**2
    f = Q(3**depth, 2**last)
    tail = Q(sum(W), W[20])*16**2*(225*f/54 + f**2/3)
    print("Cut bound", float(total), "tail", float(tail))
    assert total < Q(33, 10000) and tail < Q(301, 10000)
    assert total + tail < Q(334, 10000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    certify()
    anchor(3691, 48, 26)
    anchor(224, 16, 0)
    density()
