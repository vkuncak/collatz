"""Finite arithmetic for DICTIONARY.md. Does not test the asymptotic theorem."""

from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def strip(n, p):
    assert n > 0
    while n % p == 0:
        n //= p
    return n


def affine(word):
    """Return m=2^t, r=3^h, C with m*n' = r*n+C."""
    m, r, c = 1, 1, 0
    for k in word:
        if k == 'A':
            m, r, c = 2*m, 3*r, 3*c
        else:
            assert k == 'B'
            m, r, c = 8*m, 9*r, 9*c+m
    assert m == 2**(word.count('A') + 3*word.count('B'))
    assert r == 3**(word.count('A') + 2*word.count('B'))
    assert 0 <= c <= r-m
    return m, r, c


def replay(n, word):
    m, r, c = affine(word)
    z = n
    for k in word:
        if k == 'A':
            assert z % 2 == 0
            z = (3*z)//2
        else:
            assert k == 'B' and z % 8 == 7
            z = (9*z+1)//8
    assert m*z == r*n+c and m*(z+1) <= r*(n+1)
    return z


def run(blocks):
    full = ''.join(w*q for w, q in blocks)
    m, r, c = affine(full)
    start = (-c*pow(r, -1, m)) % m or m
    n = start
    multiplier, lhs = Q(1), Q(start)
    for w, q in blocks:
        d, p, b = affine(w)
        M, D = Q(d, p), Q(b, p)
        assert ((p-d)*n+b) % d**q == 0
        _, pp, bb = affine(w*q)
        assert Q(bb, pp) == D/(1-M)*(1-M**q)
        if b:
            a = w.index('B')
            assert b % 2**(a+1) == 2**a
            assert D >= Q(2, 3)**a / 9
            assert strip(p*n+b, 3)*b == strip(b, 3)*(p*n+b)
        lhs += multiplier*D/(1-M)*(1-M**q)
        multiplier *= M**q
        n = replay(n, w*q)
    assert n == replay(start, full)
    assert lhs == multiplier*n and lhs.numerator % m == 0
    return start


def height_example(q):
    # Lift an exponent solving 5*3^s = -1 modulo increasing powers of two.
    s = 1
    for k in range(3, 3*q):
        if (5*pow(3, s, 2**(k+1)) + 1) % 2**(k+1):
            s += 2**(k-2)
    n = 5 * 3**s
    assert (n+1) % 8**q == 0
    assert replay(n, 'B'*q)+1 == 9**q*((n+1)//8**q)
    assert strip(n, 3) == 5


if __name__ == '__main__':
    count = 0
    for d in range(1, 10):
        for letters in product('AB', repeat=d):
            w = ''.join(letters)
            run([(w, 3), ('AB', 2), (w, 1)])
            count += 1
    print(f"{count} variable bases checked with repeated powers and later reuse")
    # Rational checks for the two comparison coefficients in the example.
    assert 3**225 < 2**357 and 3**150 > 2**237
    for r in (2, 5, 10, 100):
        u, v, w = 'A'*r + 'B'*r, 'B'*r + 'A'*r, 'AB'*r
        n = run([(a, 1) for a in (u, v, u, w, v, w)])
        print(f"UVUWVW with L={4*r}, least start bit length {n.bit_length()}")
    for q in range(1, 7):
        height_example(q)
    print("Six examples for the input-height qualification passed")
