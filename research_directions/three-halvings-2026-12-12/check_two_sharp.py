"""Exact strict improvements below 24x+53 for TWO_SHARP.md."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def bounds():
    for u in range(5, 816, 27):
        r = ((u+1) & (-u-1)).bit_length()-1
        if r >= 4 and 3**r*((u+1) >> r) % 4 == 3:
            assert u == 815
    for start in range(1, 20):
        n = start
        while n != 1:
            assert n < 500
            n = (3*n+1)//2 if n % 2 else n//2
    assert Q(3, 2)**14 > 216
    assert 216*Q(11, 14)**19 < Q(9, 4)


def prefixes(s=20, j=0, e=0, D=0, bits=""):
    # 2^(j+e) (n+1) = 3^j (y+1) + D at the current endpoint n.
    if bits and s in (20, 26):
        if s == 26 and not bits.startswith("00"):
            yield j, e, D, bits
        return
    if e < 18:
        yield from prefixes(14*s % 27, j, e+1, D+2**(j+e), bits+"0")
    if j < e+2:
        yield from prefixes(14*(3*s+1) % 27, j+1, e, 3*D, bits+"1")


def formulas():
    allowed = [[(k, b) for k in range(2, 14) for b in (0, 1)
                if 2**(1-b)*3**k*14**e < 216*2**k*11**e] for e in range(19)]
    for j, e, D, bits in prefixes():
        for k, b in allowed[e]:
            t = j+e+1-b-k
            p, q = 3**k << max(0, t), 1 << max(0, -t)
            # (y+1) 3^j q = p(u+1) - q D.
            if (p >= 96*3**j*q and
                    p*816-q*D > (96*816-42)*3**j*q):
                continue
            # Solve 27p i = q(D+21*3^j) - 6p modulo 3^(j+3).
            diff = q*(D+21*3**j)-6*p
            g = 3**min(k+3, j+3)
            if diff % g:
                continue
            m = 3**max(0, j-k)
            c = (diff//g)*pow(2, -max(t, 0), m) % m
            slope = Q(p, q*3**j)
            d = 1+Q(D, 3**j)
            assert slope*816 > d and k == 2
            if b == 0:
                assert slope < 96 and slope*816-d < 96*816-43
            else:
                assert (bits, slope, d, c, m) == ("1000000", 96, 43, 0, 1)
            yield m, c, b, bits, slope, d


def check():
    bounds()
    rows = list(formulas())
    assert len(rows) == 96 and sum(w[2] for w in rows) == 1
    classes = []
    for m, c, b, *_ in sorted(rows):
        if not b and all(c % M != C for M, C in classes):
            classes.append((m, c))
    assert len(classes) == 33 and max(m for m, c in classes) == 3**11
    assert sum(Q(1, m) for m, c in classes) == Q(167035, 177147)
    assert all(c % min(m, 27) != 16 % min(m, 27) for m, c in classes)
    assert (19391-5)//27 % 27 == 16
    assert 19391 % 256 == 191
    print("95 strict improvements in 33 disjoint classes, density 167035/177147.")
    print("Sharp on the remaining 10112/177147, including every i = 16 mod 27.")
    for m in sorted(set(m for m, _ in classes)):
        print("Residues modulo", m, [c for M, c in classes if M == m])


if __name__ == "__main__":
    check()
