#!/usr/bin/env python3
"""Exact first-return fibers through the two size cutoffs in FIBERS.md."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def prefixes(u=20, j=0, e=0, offset=0, bits=""):
    # 2^(j+e) (end+1) = 3^j (start+1) + offset.
    if bits and u in (20, 26):
        if u == 26:
            yield bits, j, e, offset
        return
    if e < 13:
        yield from prefixes(14*u % 27, j, e+1, offset+2**(j+e), bits+"0")
    if j < e+2:
        yield from prefixes(14*(3*u+1) % 27, j+1, e, 3*offset, bits+"1")


def bounds():
    for m in range(1, 20):
        n = m
        while n != 1:
            assert n < 500
            n = (3*n+1)//2 if n % 2 else n//2
    heights = {2: (1, 7, 10, 16, 19, 25), 1: (2, 5, 11, 14, 20, 23),
               0: (4, 8, 13, 17, 22), -1: (26,)}
    f = {u: h for h, nodes in heights.items() for u in nodes}
    for u in f:
        for b in (0, 1):
            v = 14*(3**b*u+b) % 27
            if v != 20 and u != 26:
                assert 2*b-1 <= f[u]-f[v]
    assert Q(3, 2)**12 > 96
    assert 96*Q(11, 14)**14 < Q(27, 8)


def search(A, v, M, R, C, H, X, Y):
    # a = (A+3^v*i)/M, a+1 >= 2^R, cutoff C*(a+1)-H, x = X*(a+1)-Y.
    results = []
    words = list(prefixes())
    assert len(words) == 8489
    for bits, j, e, offset in words:
        d = 1+Q(offset, 3**j)
        for k in range(3, 12):
            for b in (0, 1):
                rho = 2**(j+e+1-b)*Q(3, 2)**k/3**j
                if rho > C and (rho-C)*2**R > d:
                    continue
                mod = 3**max(0, j+3-k-v)
                for i in range(mod):
                    y = rho*(Q(A+3**v*i, M)+1)-d
                    # On an admissible lift the denominator divides 3**j.
                    # A trial class representative can still have factors of two.
                    if (y.numerator-20*y.denominator) % 27 or y.denominator % 3 == 0:
                        continue
                    assert k == 3 and rho <= C
                    assert (C-rho)*2**R + d >= H
                    assert rho*2**R > d and rho >= X
                    assert (rho-X)*2**R >= d-Y
                    if rho == X:
                        assert d == Y
                    else:
                        assert (rho-X)*2**R > d-Y
                    results.append((bits, b, i, mod, rho/X, rho*Y/X-d))
    return sorted(results)


def check():
    bounds()
    A = search(16, 3, 1, 6, 32, 11, 8, 8)
    B = search(49, 4, 4, 7, Q(128, 3), Q(97, 3), Q(32, 3), Q(40, 3))
    # prefix, b, i, modulus, linear coefficient in x, constant in x
    assert A == sorted([
        ("000111", 1, 0, 1, 1, 0),
        ("10010011", 1, 2, 3, Q(4, 3), Q(7, 3)),
        ("0110010011", 1, 1, 9, Q(16, 9), Q(22, 9)),
        ("010110010011", 1, 16, 27, Q(64, 27), Q(70, 27)),
        ("000110011", 1, 0, 3, Q(8, 3), Q(8, 3)),
        ("01010110010011", 1, 34, 81, Q(256, 81), Q(226, 81)),
        ("10010010011", 1, 6, 9, Q(32, 9), Q(53, 9)),
        ("01000110011", 1, 4, 9, Q(32, 9), Q(26, 9)),
        ("1000011", 0, 0, 1, 4, 21)])
    assert B == sorted([
        ("00010111", 1, 0, 1, 1, 0),
        ("0011", 0, 0, 1, Q(9, 8), 11),
        ("1001000111", 1, 2, 3, Q(4, 3), Q(7, 3)),
        ("011001000111", 1, 1, 9, Q(16, 9), Q(22, 9)),
        ("01011001000111", 1, 16, 27, Q(64, 27), Q(70, 27)),
        ("00011000111", 1, 0, 3, Q(8, 3), Q(8, 3)),
        ("0101011001000111", 1, 34, 81, Q(256, 81), Q(226, 81)),
        ("1001001000111", 1, 6, 9, Q(32, 9), Q(53, 9)),
        ("0100011000111", 1, 4, 9, Q(32, 9), Q(26, 9)),
        ("1000010011", 1, 0, 1, 4, 21)])
    for row in (A, B):
        for prefix, missing in (("00", 23), ("0", 45)):
            options = [sum(not bits.startswith(prefix) and slope < 4 and i % m == c
                           for bits, _, c, m, slope, _ in row) for i in range(81)]
            assert max(options) == 1 and options.count(0) == missing
    print("8,489 prefixes. Row A has nine formulas, row B ten.")
    print("4x+21 is needed on 23/81 of the classes when excluding multiples of four.")
    print("Requiring an odd source gives 45/81.")


if __name__ == "__main__":
    check()
