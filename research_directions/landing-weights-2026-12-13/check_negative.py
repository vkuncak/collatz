"""Exact finite checks for NEGATIVE.md. Run python3 check_negative.py."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

G = F(2187, 2048)
W = "11110111000"
ROWS = {17: (0, 0, 0, 10), 21: (5, 3, 1, 7), 23: (2, 1, 1, 6),
        25: (10, 6, 1, 5), 31: (4, 2, 1, 1)}


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def trace(x, t):
    v = [x]
    for _ in range(t):
        v.append(step(v[-1]))
    return v


def low():
    """Enumerate first hits. A repeated non-target rules out every later hit."""
    assert 107**7 >= 16*72**7
    cyc = trace(-17, 11)
    assert cyc[-1] == -17 and -17 not in cyc[1:-1]
    assert ''.join(str(x % 2) for x in cyc[:-1]) == W
    hits = {}
    for n in range(1, 64):
        seen = set()
        x, h = -n, 0
        while x != -17 and x not in seen:
            seen.add(x)
            h += x % 2
            x = step(x)
        if x == -17:
            hits[n] = len(seen), h
    assert {n: v for n, v in hits.items() if n < 36} == {
        17: (0, 0), 21: (5, 3), 23: (2, 1), 25: (10, 6),
        31: (4, 2), 33: (12, 7), 34: (1, 0)}
    assert all(7*s > 11*h for n, (s, h) in hits.items() if n != 17)
    assert {n: v for n, v in hits.items() if 7*v[0]-11*v[1] <= 6} == {
        n: (s, h) for n, (s, h, _, _) in ROWS.items()}
    print("Negative period and all first hits from magnitudes 1 through 63 checked")


def coeff(s, h, j):
    return F(2**s, 3**h)*G**j


def thresholds():
    assert 3*175**11 > 192**11
    assert 2/(1-F(17, 2**21)) < F(2001, 1000)
    assert F(2001, 1000)**11 < 3**7
    assert 35**7 * 2**6 < 64**7
    assert 3**7 < 2**12 and 3**22 > 2**34
    vals = set()
    for s, h, lo, hi in ROWS.values():
        assert lo == (s+10)//11
        assert coeff(s, h, hi+1) > F(2001, 1000)
        for j in range(lo, hi+1):
            v = coeff(s, h, j)
            assert 1 <= v < F(99, 50) and 2**110 % v.denominator == 0
            vals.add(v)
    assert len(vals) == 30
    print("30 distinct coefficients with both cutoffs checked")


def words():
    for t, h in [(1, 1), (3, 2), (6, 4), (11, 7)]:
        for w in map(''.join, product('01', repeat=t)):
            if w.count('1') != h:
                continue
            if all(5*w[:i].count('1')-3*i >= 5*h-3*t for i in range(1, t+1)):
                yield w


def construct(w, M):
    """Solve for a terminal value 2^M v - 1 on the image progression."""
    a, b, c = 1, 0, 1
    for bit in w:
        if bit == '1':
            a, b = 3*a, 3*b+c
        c *= 2
    v = (1+b*pow(c, -1, a))*pow(2, -M, a) % a or a
    y = 2**M*v-1
    x, r = divmod(c*y-b, a)
    assert r == 0 and x > 32
    return x, y


def hard(x):
    return min(trace(x, x.bit_length()-1)) >= x


def marked(x):
    s = 0
    for _ in range(x.bit_length()-1):
        s += 2 if x % 2 else -3
        if s <= 0:
            return False
        x = step(x)
    return True


def sample(blocks, factor=4):
    w = ''.join(blocks)
    N = len(w)
    x, y = construct(w, factor*N)
    path = trace(x, 2*N)
    assert path[N] == y and len(set(path)) == 2*N+1
    assert ''.join(str(v % 2) for v in path[:N]) == w
    ends = {0}
    j = 0
    for block in blocks:
        j += len(block)
        ends.add(j)
    assert all(hard(path[t]) for t in ends)
    assert {t for t in range(N+1) if marked(path[t])} == ends
    return path


def examples():
    J = list(words())
    assert Counter(map(len, J)) == {1: 1, 3: 1, 6: 2, 11: 23}
    for w in J:
        for i in range(1, len(w)+1):
            assert 3**w[:i].count('1') > 2**i
    sample(J)
    print("27 growth words checked, including one concatenation as hard jumps")
    k = 12
    path = sample([W]*k, factor=2)
    x = path[0]
    assert (x+17) % 2**(11*k) == 0
    assert 2**(21*k) < x+17 < 2**(33*k)+16
    assert [i for i in range(3, 11*k+1) if path[i] % 27 == 20] == [
        11*j+d for j in range(k) for d in (6, 10)]
    for j in range(k):
        y, z = path[11*j+6], path[11*j+10]
        assert 16*z == 9*y+5
        if j+1 < k:
            assert 128*path[11*j+17] == 243*z+454
        assert (4*z+1) % 81 in (27, 54)
        if j:
            assert (4*y+1) % 729 in (243, 486)
    sources = set()
    for n, (s, h, lo, hi) in ROWS.items():
        for j in range(lo, hi+1):
            m = coeff(s, h, j)*(x+17)-n
            assert m.denominator == 1 and x <= m <= 2*x
            m = int(m)
            assert trace(m, s)[-1] == path[11*j]
            sources.add(m)
    assert len(sources) == 30 and path[110] in sources
    print("12 long jumps, landing dates, ternary valuations and all 30 sources checked")


if __name__ == '__main__':
    low()
    thresholds()
    examples()
