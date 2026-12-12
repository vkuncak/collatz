"""Finite illustrations and cross-checks for COALESCENCE.md and BRIDGE.md."""
from collections import Counter

if not __debug__:
    raise RuntimeError("Do not disable checks with -O")


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def walk(x, t):
    for _ in range(t):
        x = step(x)
    return x


def path(x, word):
    for bit in word:
        assert int(bit) == x % 2
        x = step(x)
    return x


def first(x):
    t = 0
    while x != 1:
        assert x > 0 and t < 2000
        x = step(x)
        t += 1
    return t


def v2(x):
    assert x
    return (x & -x).bit_length()-1


def children(d, b):
    """Q=3^d P+b, orient by smaller exponent. On a tie orient for nonnegative gap."""
    for a in (0, 1):
        c = (a+b) % 2
        e = d+c-a
        if e < 0:
            assert d == 0 and a == 1 and c == 0
            yield 1, (1-3*b)//2
        else:
            twice = 3**c*b+c-3**e*a
            assert twice % 2 == 0
            yield e, abs(twice//2) if not e else twice//2


def enumerate_pair(d, b, n):
    weights = Counter({(d, abs(b) if d == 0 else b): 1})
    for t in range(n):
        new = Counter()
        for state, count in weights.items():
            for child in children(*state):
                new[child] += count
        weights = new
        assert sum(weights.values()) == 2**(t+1)
    # Compare with two ordinary lifts per residue. Equality on both
    # is equivalent to equality of the affine functions.
    def equal(x):
        return walk(x, n) == walk(3**d*x+b, n)
    m = 2**n
    direct = sum(equal(x+m) and equal(x+2*m) for x in range(m))
    assert direct == weights[0, 0]
    print("Pair", d, b, "identities", direct, "of", m)


def test_reductions():
    for b in range(1, 1000):
        if b % 2 == 0:
            r, t, target = 0, 1, b//2
        elif b == 1:
            r, t, target = 4, 3, 0
        elif b % 4 == 3:
            r, t, target = 2, 2, (3*b-1)//4
        else:
            r, t, target = (2-b) % 4, 2, (3*b+1)//4
        for u in (1, 2):
            x = r+(u << t)
            assert walk(x+b, t)-walk(x, t) == target < b


def test_powers():
    for s in range(1, 50):
        for sp in range(s):
            for fun, shift in [(lambda i: 2*i+2, 3),
                               (lambda i: 2*3**(2*i)+1, 6),
                               (lambda i: 2*3**(2*i+1)+1, 6),
                               (lambda i: 2*pow(3, 4+(i << 54), 2**80)+1, 59)]:
                a, b = [pow(3, fun(i)-1, 2**80) for i in (s, sp)]
                assert v2(a-b) == shift+v2(s-sp)


def test_bridge():
    for i in range(50):
        x = 15+64*i
        v = (x-14)*pow(3, -1, 64) % 64
        assert v == 43 and path(v, "110101") == (81*v+101)//64
        assert path(x, "111100") == (81*x+65)//64
        x = 96+128*i
        v = (x-14)*pow(3, -1, 128) % 128
        assert v == 70 and path(v, "0110000") == (9*v+10)//128
        assert path(x, "0000011") == (9*x+160)//128
    for h in (1, 4, 15, 31):
        for u in (1, 2):
            # CRT on the exact normalized parameter in BRIDGE.md.
            r = (5+17*3**13*u)*pow(64, -h, 3**14) % 3**14
            for modulus, target in ((17, 5*pow(64, -h, 17)),
                                    (128, 33*pow(81, -h-1, 128))):
                unit = 3**14 if modulus == 17 else 17*3**14
                r += unit*((target-r)*pow(unit, -1, modulus) % modulus)
            for i in range(128):
                a = r+17*128*3**14*i
                x, rem = divmod(81*64**h*a-65, 17)
                assert rem == 0 and x % 3**18 == 20+u*3**17
                p, rem = divmod(9*x-103, 16)
                assert rem == 0 and p % 27 == 20 and 0 < p < x
                z = path(x, "111100"*h+"0000011")
                y = path(p, "01"+"110101"*(h-1)+"0110000")
                assert z == 3*y+2
                n = v2(z+1)
                zn, yn = walk(z, n), walk(y, n)
                assert yn % 2 == 0 and zn == 3*yn+2
                if yn % 4 == 2:
                    assert walk(zn, 2) == walk(yn, 2)
                else:
                    assert walk(zn, 2) == 9*walk(yn, 2)+2
                if h == 15 and i == 0:
                    record = a, first(z), first(y)
                    assert record == [(8207558177, 645, 588), (4738311329, 668, 351)][u-1]
                    print("Asynchronous example", record)
    print("Bridge and complementary branch verified for 1024 starts")


if __name__ == "__main__":
    assert first(2) == 1 and first(20) == 6
    test_reductions()
    test_powers()
    for case in [(0, 1), (0, -2), (1, 2), (1, 1), (1, -5), (2, 2)]:
        enumerate_pair(*case, 15)
    test_bridge()
