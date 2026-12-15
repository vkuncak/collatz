"""Compare Chapter 61 with finite unsigned machines and modular inversion.

Run with Python 3.10+ and no dependencies. An itinerary may repeat a
shorter lap. "Lap" includes the cycles through the loop exits.
"""
from itertools import product


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def corrections(u):
    p = len(u)
    m = 3**sum(u)
    c = 0
    for i, e in enumerate(u):
        if e:
            c = 3*c+(1 << i)
    out = []
    d = m-(1 << p)
    for e in u:
        out.append(c)
        c = (3*c-d)//2 if e else c//2
    assert c == out[0]
    return d, out


def columns(u, bits):
    """One integer per phase. Work in a positive denominator for both signs."""
    d, costs = corrections(u)
    a = costs if d > 0 else [c-d for c in costs]
    for b in range(bits):
        if all((v & 1) == int(d < 0) for v in a):
            yield b
        a = [(v+abs(d)*(v & 1))//2 for v in a]


def direct(u, b):
    """Use just one congruence, then replay to check all other phases."""
    d, c = corrections(u)
    cap = 1 << b
    x = -c[0] * pow(d, -1, 2*cap) % (2*cap)
    y = x
    for e in u:
        if y & 1 != e:
            return False
        y = step(y) % cap
    return y == x


def small_words(b, limit):
    """Read all words returning to their starting states, with no congruences."""
    cap = 1 << b
    words = set()
    for x in range(cap):
        y, u = x, ()
        for _ in range(limit):
            u += (y & 1,)
            y = step(y) % cap
            if x == y:
                words.add(u)
    return words


def cross_check(limit=12):
    graphs = {b: small_words(b, limit) for b in range(1, 16)}
    total = 0
    for p in range(1, limit+1):
        for u in product((0, 1), repeat=p):
            bits = set(columns(u, 64))
            assert all((u in words) == (b in bits) for b, words in graphs.items())
            assert direct(u, 63) == (63 in bits)
            if 3**sum(u) > 2**p:
                seq = sorted(bits)
                assert all(a+12 <= b for a, b in zip(seq, seq[1:]))
            total += 1
    print(total, "words against every state at widths 2 to 16 and replay at 64")


def seven():
    u = (1,)*6+(0,)
    bits = set(columns(u, 1000))
    assert bits == {b for b in range(1, 1000) if b % 25 in (0, 12)}
    assert all(direct(u, b) == (b in bits) for b in range(1, 1000))
    print("first widths:", [b+1 for b in sorted(bits)[:10]])
    for k in range(1, 41):
        n = 25*k+6
        x = 64*((2**(25*k)-1)//601)-1
        y, mask = x, 0
        assert 601*x+665 == 1 << n
        for i in range(n+1):
            assert 128**i * y**7 >= 729**i * x**7
            mask |= y
            if i == 6:
                assert {b for b in range(1, n-i) if not mask & (1 << b)} == {
                    b for b in bits if b+i < n}
            if i < n:
                assert (y & 1) == u[i % 7]
            y = step(y)
        y = x
        for i in range(n):
            assert all(not y & (1 << b) for b in bits if b+i < n)
            y = step(y)
    print("40 exact starts through N = 1006")


if __name__ == "__main__":
    cross_check()
    seven()
