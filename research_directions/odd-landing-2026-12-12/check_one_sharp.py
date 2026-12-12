"""Exact first-return fibers of long odd runs after one halving."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def bounds():
    for start in range(1, 20):
        n = start
        while n != 1:
            assert n < 250
            n = (3*n+1)//2 if n % 2 else n//2
    heights = {2: (1, 7, 10, 16, 19, 25), 1: (2, 5, 11, 14, 20, 23),
               0: (4, 8, 13, 17, 22), -1: (26,)}
    f = {u: h for h, nodes in heights.items() for u in nodes}
    for u in f:
        for b in (0, 1):
            v = 14*(3**b*u+b) % 27
            if v != 20 and u != 26:
                assert 2*b-1 <= f[u]-f[v]
    assert Q(3, 2)**16 > 648 and Q(11, 14)**22 < Q(1, 192)


def prefixes(s=17, j=1, e=0, D=0, bits="1"):
    # An odd input from residue 20 reaches residue 17.
    # 2^(j+e)(n+1) = 3^j(y+1)+D at the current endpoint n.
    if s in (20, 26):
        if s == 26:
            yield j, e, D, bits
        return
    if e < 21:
        yield from prefixes(14*s % 27, j, e+1, D+2**(j+e), bits+"0")
    if j < e+2:
        yield from prefixes(14*(3*s+1) % 27, j+1, e, 3*D, bits+"1")


def formulas(delta):
    """Yield (modulus, residue, prefix, last parity, slope in x, intercept)."""
    U = 72*4**delta
    # h is the exponent left in the odd part after the 26 run.
    allowed = [[(h, b) for h in range(3, 16) for b in (0, 1)
                if 4*2**delta*3**h*14**e < 9*U*2**(h+b)*11**e]
               for e in range(22)]
    powers = [3**j for j in range(27)]
    count = 0
    for j, e, D, bits in prefixes():
        count += 1
        for h, b in allowed[e]:
            t = j+e+delta-b-h
            p, q = powers[h] << max(0, t), 1 << max(0, -t)
            # q*3^j*(y+1) = p*(u+1) - q*D.
            if p >= U*q*powers[j] and 200*p-q*D > (200*U-42)*q*powers[j]:
                continue
            # 27p i = q*(D+21*3^j) - 11p modulo 3^(j+3).
            diff = q*(D+21*powers[j])-11*p
            g = powers[min(h+3, j+3)]
            if diff % g:
                continue
            m = powers[max(j-h, 0)]
            c = (diff//g)*pow(2, -max(t, 0), m) % m
            rho = Q(p, q*powers[j])
            d = 1+Q(D, powers[j])
            assert h == 3 and 200*rho > d
            if bits == "1000000":
                assert (rho, d, b, m) == (U, 43, 1-delta, 1)
            else:
                assert rho < U and 200*rho-d < 200*U-43
                if delta:
                    assert bits.endswith("0011") and b == 1
            yield m, c, bits, b, rho/2, rho-d
    assert count == 443768


def check(delta):
    rows = sorted(formulas(delta))
    assert len(rows) == (13 if delta else 8) and rows[0][0] == 1
    classes = []
    for m, c, bits, b, slope, offset in rows:
        print(m, c, bits, b, slope, offset)
        if m > 1 and all(c % M != C for M, C in classes):
            classes.append((m, c))
    assert max(m for m, _ in classes) == (2187 if delta else 243)
    mass = sum(Q(1, m) for m, c in classes)
    if delta:
        assert classes == [(9, 7), (27, 6), (27, 19), (81, 12), (81, 42),
                           (81, 49), (243, 39), (243, 105), (243, 112),
                           (243, 138), (729, 354), (2187, 1974)]
        assert all(c % 3 != 2 for _, c in classes)
        assert mass == Q(526, 2187)
    else:
        assert classes == [(3, 0), (9, 4), (9, 7), (27, 20), (81, 32), (243, 41)]
        assert mass == Q(148, 243)
    print("delta", delta, "sharp fraction", 1-mass)


if __name__ == "__main__":
    bounds()
    check(1)
    check(0)
