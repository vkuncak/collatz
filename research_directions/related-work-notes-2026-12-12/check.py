"""Reproduce the finite checks in the five notes, using Python 3.9+.

Run with --primes to include the optional SymPy reproduction in 04-crowns.
No web requests, input datasets or floating-point comparisons are needed.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from math import comb, gcd, prod

if not __debug__:
    raise RuntimeError("Enable assertions when running these checks.")


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def ordinary(x):
    return 3*x+1 if x % 2 else x//2


def valuation(x, p):
    assert x > 0
    k = 0
    while x % p == 0:
        k += 1
        x //= p
    return k


def runs():
    for n in range(1, 4097):
        u = ordinary(n)
        x, odd = u, 0
        for s in range(1, 101):
            if x == 1:
                break
            odd += x % 2
            x = ordinary(x)
            assert 3**odd * 2**s * x <= u * 20**odd
        if n % 2:
            k = valuation(n+1, 2)
            z, y = n, (n-1)//2
            for _ in range(k):
                assert z % 2
                z = shortcut(z)
                y = shortcut(y)
            assert z == (n+1) * 3**k // 2**k - 1 and z % 2 == 0
            if z % 4 == 0:
                assert z//4 == shortcut(y)
    print("Ordinary prefixes and Hercher's merger through start 4096 verified")


def offset(w):
    b = 0
    for i, bit in enumerate(w):
        if bit == '1':
            b = b*3 + (1 << i)
    return b


def rotations(w):
    return [w[i:]+w[:i] for i in range(len(w))]


def christoffel(n, r):
    w = ['0']*n
    for j in range(r):
        w[j*n//r] = '1'
    return ''.join(w)


def extrema():
    w = '1110000100'
    mu = lambda v: sum(k+1 for k, bit in enumerate(v) if bit == '1')
    assert sorted(map(mu, rotations(w)))[:2] == [14, 16]
    v = '1001110000'
    assert v in rotations(w) and mu(v) == 16
    assert offset(w) == 185 and offset(v) == 179
    assert offset('1010') == offset('10100') == 7
    assert [offset(v) for v in rotations('11010')] == [23, 37, 58, 29, 46]
    assert offset(christoffel(10, 6)) == 1357 and offset('1101011100') == 1229
    for n in range(1, 17):
        scores = [Counter() for _ in range(n+1)]
        for k in range(1 << n):
            v = format(k, f'0{n}b')
            parts = rotations(v)
            if v != min(parts):
                continue
            scores[v.count('1')][min(map(offset, parts))] += 1
        for r, records in enumerate(scores):
            w = christoffel(n, r)
            u = offset(w)
            assert max(records) == u and records[u] == 1
            if 3**r < 2**n and n < 2*r:
                t = r // gcd(n, r)
                p = [j*n//r for j in range(r)]
                loss, j = min((2**(p[h]-1)*3**(r-1-h), h)
                              for h in range(r-t+1, r) if p[h] == p[h-1]+2)
                v = w[:p[j]-1]+'10'+w[p[j]+1:]
                assert sorted(records)[-2] == u-loss and records[u-loss] == 1
                assert min(map(offset, rotations(v))) == u-loss
    u = offset(christoffel(485, 306))
    assert 3**306 < 2**485 < 3**307
    assert 72058065108 < Q(10**6*u, 2**485-3**306) < 72058065109
    # Bracket 1/(2^(485/306)-3) by raising to the 306th power.
    assert (3+Q(100, 9978080))**306 < 2**485 < (3+Q(100, 9978079))**306
    n, r, h = 217976794617, 137528045312, 370000
    assert gcd(n, r) == 1 and n//5 == 43595358923 and n < 2**38
    k, b = Q(1585, 1000), Q(143, 10)
    assert Q(n, 2*h+2)-1 > 38*b+k*(1+h//2)
    assert Q(1024, 6)-1 > 10*b+2*k
    assert Q(8192, 5)-Q(2, 3) > 13*b+k*(1+Q(8192, 10))
    assert Q(1, 6) > b/(1024*Q(69, 100))
    assert Q(1, 5)-k/10 > b/(8192*Q(69, 100))
    print("Rotation classes through length 16 and the large-period comparisons verified")


def label(n):
    v = (n if n % 2 else n//2) + 1
    a, b = valuation(v, 2), valuation(v, 3)
    return v//(2**a*3**b), a+b


def coordinates(primes):
    n, crowns, all_labels, odd_labels = 27, [], set(), set()
    while True:
        lam, k = label(n)
        all_labels.add(lam)
        if n % 2:
            odd_labels.add(lam)
        if n % 12 in (0, 8):
            crowns.append(n)
        if n == 1:
            break
        n = ordinary(n)
    assert crowns == [668, 3644, 4616, 488, 92, 80, 20, 8]
    assert (len(all_labels), len(odd_labels)) == (21, 14)
    X = 10**7
    assert sum(X//(3*2**j) for j in range(2, X.bit_length())) == 1666654
    assert X//12 + (X-1)//12 + (X-2)//24 == 2083332
    for lam in range(1, 109, 2):
        if lam % 3 == 0:
            continue
        marked = 0
        for k in range(2, 20):
            row = [2*(lam*2**k-1)]
            for _ in range(2*k):
                row.append(ordinary(row[-1]))
            assert all(label(n) == (lam, k) for n in row)
            hits = [j for j, x in enumerate(row) if x % 27 == 20]
            u = lam*2**k
            assert hits == ([0] if u % 27 == 11 else [3] if u % 9 == 5 else [])
            marked += len(hits)
        assert marked == 4
    for i in range(65536):
        x = 20 + 27*i
        lam, k = label(x)
        assert (k >= 3) == (i % 4 == 1 or i % 16 == 14)
        if k < 3:
            continue
        s = (lam*3**k-1)//2 % 2
        pred = (lam*3**(k+s-3)-3)//4
        y = x
        gap = k + (1 if x % 2 else 3)
        for j in range(1, gap+1):
            y = shortcut(y)
            assert y > 1 and (y % 27 == 20) == (j == gap)
        assert y == 27*pred+20 and valuation(4*pred+3, 3) == k+s-3
    # Numerators of the harmonic function, in order of unit residues.
    residues = [u for u in range(27) if u % 3]
    h = dict(zip(residues, [11664, 11648, 5824, 11658, 11816, 11544,
                           11653, 12000, 0, 11680, 11772, 11632,
                           12368, 0, 6000, 13088, 14632, 17264]))
    assert h[26] == 17264 and h[20] == 0
    for u in residues:
        if u not in (20, 26):
            assert 2*h[u] == h[14*u % 27]+h[14*(3*u+1) % 27], u
    assert Q(h[10]+h[17], 2*h[26])*Q(3, 2) == Q(69855, 69056)
    moduli = [5, 13, 97, 17, 401]
    assert 6*prod(moduli) == 257887110 and 45410711 % 6 == 5
    assert all(a*a % 13 != 8 for a in range(13))
    covered = set()
    for p, order, u, value in zip(moduli, [2,4,8,16,16], [0,1,3,7,15], [1,8,64,5,268]):
        assert pow(3, 1200, p) == 1
        assert pow(3*pow(2, -1, p), u, p) == value == 45410711 % p
        z = 2*pow(3, -1, p)
        assert pow(z, order, p) == 1 and pow(z, order//2, p) != 1
        covered.update(range(u, 16, order))
    assert covered == set(range(16))
    print("Rows, first 65536 landing indices, ternary bias and prime covering verified")
    if primes:
        from sympy import isprime

        def count(lam, k):
            return sum(isprime(lam*2**a*3**(k-a)-1) for a in range(1, k+1))

        assert [sum(count(lam, k) for k in range(1,21)) for lam in (5,59)] == [69,29]
        assert [k for k in range(3,301) if k % 4 != 2 and count(1, k) == 0] == [
            84,100,116,149,156,165,176,184,188,200,252,261,284,300]
        print("SymPy classifications through row 300 reproduced (probable primes above 2^64)")


def prefix_lengths(x, remaining):
    if remaining == 0:
        return {d for d in range(18) if (x << d) % 27 == 20}
    result = set()
    for d in range(18):
        u = x << d
        if u % 9 in (2, 8):
            for tail in prefix_lengths((2*u-1)//3, remaining-1):
                result.add(d+1+tail)
    return result


def paradoxes():
    for x in range(20, 729, 27):
        assert set(range(18,36)) <= prefix_lengths(x, 3)
    pairs, starts, both = Counter(), set(), []
    for n in range(3, 4615):
        q, y, minimum, visits, first = 0, n, n, 0, None
        for j in range(1, 93):
            q += y % 2
            y = shortcut(y)
            minimum = min(minimum, y)
            if y % 27 == 20:
                visits += 1
                if y < n and not first:
                    first = (j, y)
            if 3**q < 2**j and y >= n:
                assert minimum < n
                pairs[j, q] += 1
                starts.add(n)
                if y % 27 == n % 27 == 20:
                    both.append((n, j, q, y, visits, first))
    assert pairs == {(8,5):5, (27,17):50, (46,29):231, (54,34):2,
                     (65,41):244, (73,46):56, (92,58):5}
    assert sum(pairs.values()) == 593 and len(starts) == 550
    assert sum(c for (j,q), c in pairs.items() if j <= 60) == 288
    assert both == [(884,46,29,911,8,(9,47)), (1127,65,41,1154,11,(28,182))]
    for q, j in [(5,8), (17,27), (29,46), (41,65), (46,73)]:
        best = max(Q(a,b) for b in range(1,j+1) for a in range(b) if 3**a < 2**b)
        assert best == (Q(q,j) if j != 73 else Q(41,65))
    assert offset('10101') == 37 and 2**5-3**3 == 5
    for f, expected in [(256,7933), (1,219)]:
        assert sum(comb(8,q)*(1 + (3**q-2**q)*f//(2**q*(256-3**q)))
                   for q in range(6)) == expected
    print("27 lifts, 593 pairs, 550 starts, two section pairs and ratio tests verified")


def logs(n):
    t = Q(n-1, n+1)
    lo = 2*sum(t**j/j for j in range(1, 201, 2))
    return lo, lo + 2*t**201/(201*(1-t*t))


def return_bound():
    m = 2**34
    k, a = Q(1585, 1000), Q(584, 1000)
    l2, u2 = logs(2)
    l3, u3 = logs(3)
    assert l2 > Q(69,100) and (1+a)*u2 < l3 < u3 < k*l2
    assert (3*m+1)**200 < 2**317 * m**200
    assert 1000*(3*m+1) < 2*m*1501 and 2/k-1 > Q(26,100)
    bounds = [
        (10439860591,6586818670,9809721694,6189245291,20249582285,Q(1,10**11)),
        (630138897,397573379,357638239,225644606,987777136,Q(1,10**10)),
        (272500658,171928773,357638239,225644606,630138897,Q(1,10**9)),
        (102225496,64497107,85137581,53715833,187363077,Q(8,10**9)),
    ]
    for p,q,r,s,cap,lo in bounds:
        assert p*s-q*r == 1 and p+r == cap
        assert r*u2 < s*l3 and p*l2-q*u3 > lo

    def upper(c, b):
        return (64+((b-4)/a+3+2/a)*(k**(33-c)+c))/Q(26,100)

    assert 3+2/a < 4/a
    assert upper(1,1024) < (64+1024/a*(k**32+1))/Q(26,100) < 2**34
    assert 7+Q(133,10)*34 < 1024 and Q(133,10) < 1024*l2
    tail = Q(1,2**44)
    cases = [
        (2**34, 2**34, 32*tail),
        (upper(1,44), 726000000, Q(1,2**36)+31*tail),
        (max(upper(1,36),upper(2,44)),593000000,3*Q(1,m)+29*tail),
        (upper(4,44),183000000,32*Q(1,m)),
    ]
    for (f, cutoff, total), (_,_,_,_,cap,lo) in zip(cases,bounds):
        assert f <= cutoff < cap and Q(7,2)*total < lo
    print("All four rational comparisons through 32 returns verified")


if __name__ == '__main__':
    options = argparse.ArgumentParser()
    options.add_argument('--primes', action='store_true')
    args = options.parse_args()
    runs()
    extrema()
    coordinates(args.primes)
    paradoxes()
    return_bound()
