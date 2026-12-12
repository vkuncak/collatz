"""Exact checks for GAPS.md. No large Mersenne source is constructed."""
from fractions import Fraction
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")

K = 59
D = 1017098322077811559
ROOT = 3**163 % 2**K
DEPTH = 18
BASE = 167758
SLOPE = 99889


def offset(a, n):
    """For input a-1 use (3^k a + c)/2^n and only n low bits of a."""
    low = (a-1) % 2**n
    k, c = 0, -1
    for i in range(n):
        if low % 2:
            low = (3*low+1)//2
            k += 1
            c = 3*c+2**i
        else:
            low //= 2
    return k, c


def value(j, n):
    # Return 3^L modulo 2^n. The exponent can be reduced modulo 2^n.
    exponent = 2*pow(3, 4+(j << 54), 2**n)+1
    return pow(3, exponent, 2**n)


def certificate():
    assert ROOT == 91199206354744731
    for gap, want in [(0, (19, D)), (7, (27, 3*D-5*2**K)),
                      (9, (28, D+2*2**K))]:
        a = 3**(163-gap)
        assert a % 2**K == ROOT*pow(3, -gap, 2**K) % 2**K
        assert offset(a, K) == want
        print("gap", gap, "odd count and signed offset", want)

    for j in [0, 1, 2, 10, 2**18-1, 2**85+33]:
        a = value(j, K+DEPTH)
        assert a % 2**K == ROOT
        assert (3**19*a+D)//2**K % 2**DEPTH == (BASE+SLOPE*j) % 2**DEPTH

    # The first nonbase index also has a gap-one merger on a deeper class.
    a = value(1, 173)
    k, c = offset(a, 173)
    assert (k, c) == (77, 10412310353054792567400800336496960001580187395314495)
    assert offset(a*pow(3, -1, 2**173), 173) == (k+1, c)
    print("j = 1 mod 2^114: gap 1 at tail time 173")

    assert pow(2, -7, 27)*21 % 27 == 24
    assert pow(2, -9, 27)*21 % 27 == 6
    table = [(50, 81, "EEEEO"), (77, 81, "EEOEEE"),
             (104, 243, "EEEEOOE"), (185, 243, "EEOEEEOE"),
             (23, 243, "EEEEOEEOEE")]
    for u in range(23, 243, 27):
        word, = [w for a, m, w in table if u % m == a]
        v, step = u, 243
        for letter in word:
            v *= 2
            step *= 2
            if letter == "O":
                assert (v-1) % 3 == step % 3 == 0
                v = (v-1)//3
                step //= 3
        assert v % 27 == 20 and step % 27 == 0 and step < 128*243
    print("All nine mod-243 lifts of 23 mod 27 covered")


def step(pair, residue, modulus):
    a, b = pair
    n, rem = divmod(a*residue+b, modulus)
    assert not rem
    return (3*a, 3*b+modulus) if n % 2 else pair


def lift(residue, depth, forms, hits, winners):
    if depth == DEPTH:
        return
    m = 2**depth
    for z in (residue, residue+m):
        a, b, c = new = tuple(step(form, z, m) for form in forms)
        if a == b or a == c:
            gap = 9 if a == b else 7
            hits[depth+1, gap] += 1
            for i in range(z, 2**DEPTH, 2*m):
                assert i not in winners
                winners[i] = (depth+1, gap)
        else:
            lift(z, depth+1, new, hits, winners)


def direct(z, depth):
    # A different check. Compare two actual lifts whose separation fixes
    # the slope and whose identical parities extend to the entire cylinder.
    x = [z, z+2, 3*z-5]
    y = [z+2**depth, z+2**depth+2, 3*(z+2**depth)-5]
    for t in range(1, depth+1):
        x = [(3*i+1)//2 if i % 2 else i//2 for i in x]
        y = [(3*i+1)//2 if i % 2 else i//2 for i in y]
        if x[0] == x[1] and y[0] == y[1]:
            return t, 9
        if x[0] == x[2] and y[0] == y[2]:
            return t, 7
    return None


def main():
    certificate()
    hits, winners = Counter(), {}
    lift(0, 0, ((1, 0), (1, 2), (3, -5)), hits, winners)
    for t in range(1, DEPTH+1):
        print(t, hits[t, 9], hits[t, 7])
    assert len(winners) == 91890
    assert sum(c*2**(DEPTH-t) for (t, gap), c in hits.items()) == len(winners)
    assert (BASE + 10*SLOPE) % 16 == 8
    assert SLOPE % 2 == 1
    assert (BASE+SLOPE) % 2**DEPTH not in winners
    for z in range(2**DEPTH):
        assert winners.get(z) == direct(z+2**DEPTH, DEPTH)
    print("Two-lift replay agrees. Certified fraction:",
          Fraction(len(winners), 2**DEPTH), "remaining:", 2**DEPTH-len(winners))


if __name__ == "__main__":
    main()
