"""Integer checks and small-scale tests for BRIDGE.md and SLOW.md. Python 3.10+.

The separation estimate for all sufficiently large s uses Schlickewei's
theorem. No finite cutoff for that theorem is assumed or checked here.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


def constants():
    assert 3**6309 < 2**10000 < 3**6310
    # H_2(rho) > H_2(.631) > .9499
    assert 1000**10000 > 2**9499 * 631**6310 * 369**3690
    w = Fraction(5, 3)
    assert (1+w)**10000 < 2**9503 * w**6308
    assert (1+w)**10001 < 2**9503 * w**6309
    assert (1+6*w**2+w**4)**10000 < 2**28063 * w**(4*6308)
    exponent = Fraction(9503+10, 20000) + Fraction(28063+3*9503, 40000)
    assert exponent == Fraction(188995, 100000) < Fraction(189, 100)
    print("Exact rate checks passed.")


def parity(x, s):
    bits = []
    for _ in range(s):
        b = x % 2
        bits.append(b)
        x = ((1+2*b)*x+b)//2
    return tuple(bits), x


def offset(bits):
    f = 0
    for i, b in enumerate(bits):
        f = (1+2*b)*f + b*2**i
    return f


def positive_prefixes(bits):
    p = 1
    for j, b in enumerate(bits, 1):
        p *= 1+2*b
        if p <= 2**j:
            return False
    return True


def incoming(P, Q, s, v):
    addresses = set()
    for j in range(v, s+1):
        for bits in product((0, 1), repeat=j):
            if sum(bits) == v:
                addresses.add((offset(bits)*pow(2**j, -1, Q)) % Q)
    direct = {y % Q for j in range(v, s+1) for x in range(2**j)
              for bits, y in [parity(x, j)] if sum(bits) == v}
    assert direct == addresses
    return {y*pow(P, -1, Q) % Q for y in addresses}


def energy(S, modulus=None):
    diffs = Counter((a-b) % modulus if modulus else a-b for a in S for b in S)
    return sum(n*n for n in diffs.values())


def reverse_check(j=12):
    # Exercise the inverse formulas for every j-bit word and a repeated cycle.
    # The algebra holds for any j. This sample uses H=1024, H^(-1/10)=1/2.
    deep = other = 0
    for start in range(1, 2**j+1):
        path = [start]
        for _ in range(j):
            x = path[-1]
            path.append((3*x+1)//2 if x % 2 else x//2)
        path.reverse()
        y = path[0]
        slopes = [Fraction(1)]
        correction = 0
        m = 0
        for i, x in enumerate(path[1:], 1):
            m += x % 2
            r = Fraction(2**i, 3**m)
            slopes.append(r)
            correction += (x % 2)/(3*r)
            assert x == r*(y-correction)
        i = slopes.index(min(slopes))
        if 2*slopes[i] < 1:
            assert 0 <= 3*(slopes[i]*y-path[i]) <= i
            deep += 1
        else:
            assert 0 <= 3*(r*y-start) <= 2*j*r
            other += 1
    assert deep and other
    print("Reverse paths checked for both cases:", deep, other)


def test(s):
    # At small scales |m-rho*s| <= .0001*s often has no solutions.
    # Use ceil(rho*s) for m and zero prefix slack so the identities are exercised.
    P = 2**s
    v = max(j for j in range(s+1) if 3**j <= P)
    Q, m, L = 3**v, v+1, 3**(v+1)
    C = incoming(P, Q, s, v)
    D = {b for b in range(P) if sum(parity(L*b % P, s)[0]) >= m}
    patterns = [parity(x, s) for x in range(P)]
    assert len({bits for bits, _ in patterns}) == P
    U = {x for x, (bits, _) in enumerate(patterns)
         if sum(bits) == m and positive_prefixes(bits)}
    data = {}
    for x in U:
        bits, a = patterns[x]
        F = offset(bits)
        assert P*a == L*x+F
        A, B = a*pow(L, -1, P) % P, x*pow(P, -1, Q) % Q
        u, t = (P*B-x)//Q, (L*A-a)//P
        assert -3 < u < P and x == -Q*u % P
        assert F == P*L*(A-B)+L*Q*u-P**2*t
        data[x] = (A, B)
    R = Counter(b-c for b in D for c in C)
    sq = sum(n**2 for n in R.values())
    assert sq**2 <= energy(D)*energy(C)
    w = Fraction(5, 3)
    assert energy(D, P)*w**(4*m) <= (1+6*w**2+w**4)**s
    mult = max(Counter(A-B for A, B in data.values()).values())
    totals = []
    for start in (1, 10**35+9*P+3):
        Z = start//P
        upper = 0
        for i in range(3):
            for j in range(5):
                h = Z % P - Z % Q - i*P + j*Q
                term = sum(R[A-B+h] for A, B in data.values())
                assert term**2 <= len(U)*mult*sq
                upper += term
        count = 0
        for y in range(start, start+P*P):
            x, z = y % P, y//P-Z
            if x not in U:
                continue
            A, B = data[x]
            i, b = divmod(Z % P+z+A, P)
            j, c = divmod(Z % Q+z+B, Q)
            assert 0 <= i <= 2 and 0 <= j <= 4
            assert b-c == A-B+Z % P-Z % Q-i*P+j*Q
            assert (b in D) == (sum(parity(y, 2*s)[0][s:]) >= m)
            assert c == pow(P, -1, Q)*y % Q
            count += b in D and c in C
        assert count <= upper
        totals.append(count)
    print(s, len(U), len(C), len(D), mult, *totals)


if __name__ == "__main__":
    constants()
    reverse_check()
    print("s |U| |C| |D| maxMultiplicity countNear countFar")
    for scale in range(2, 11):
        test(scale)
