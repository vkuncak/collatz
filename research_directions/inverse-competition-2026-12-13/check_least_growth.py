"""Finite checks of the reverse comparison and least-growth examples."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def record(n):
    x, b, w = 9*n-1, 0, ""
    while x > 1 and b < 1:
        w += str(x % 2)
        b += 2*(x % 2)-1
        x = (3*x+1)//2 if x % 2 else x//2
    assert x == 1 or x % 9 == 8
    return (x+1)//9, w


def trajectory(n, k):
    words = []
    for _ in range(k):
        n, word = record(n)
        assert n > 0
        words.append(word)
    return n, words


def passes(word):
    num, den = 7, 1
    for gap in word[::-1].split("1")[:-1]:
        j = len(gap)
        if j > 1 or j == 1 and num > 5*den:
            return False
        num, den = 2**(j+1)*num+den, 3*den
    return True


def table():
    for s, a, result in [(0, 0, 5), (1, 0, 7), (2, 2, Q(463, 81)),
                         (3, 3, Q(4775, 729)), (4, 5, Q(137501, 19683))]:
        r = Q(7)
        for j in [0]*(a+1) + [1]*s:
            if j:
                assert r <= 5
            r = (2**(j+1)*r+1)/3
        assert r == result <= 7

    def f(t):
        return 5/(8*t)+1/(128*t**3)+1/(1024*t**4)+1/(16384*t**6)
    assert f(Q(647, 1000)) > 1 > f(Q(648, 1000))


def examples():
    for t in range(24):
        m, u = trajectory(39+96*t, 3)
        mm, v = trajectory(52+128*t, 3)
        assert m == mm == 99+243*t
        assert "".join(u) == "01111" and "".join(v) == "1100111"
        m, u = trajectory(199513599+2**30*t, 8)
        mm, v = trajectory(149635200+3*2**28*t, 8)
        assert m == mm == 215961570+3**19*t
        assert u == ["01"*j+"1" for j in (1, 1, 1, 0, 7, 1, 0, 0)]
        assert len("".join(v)) == 28
        assert not passes("".join(u))


def scan(bound, k):
    seen = [{} for _ in range(k)]
    accepted = [0]*k
    competitors = 0
    for n in range(1, bound+1):
        canonical = growth = True
        m, w = n, ""
        for level in range(k):
            m, piece = record(m)
            if not m:
                break
            w += piece
            canonical &= piece == "01"*(len(piece)//2)+"1"
            growth &= piece in ("1", "011")
            valid = canonical and passes(w)
            assert not growth or valid
            if valid:
                accepted[level] += 1
            if m in seen[level]:
                assert not valid
                start, h, growing = seen[level][m]
                if growing:
                    assert w.count("1") > h and 3*n >= 4*start
                    competitors += 1
            else:
                seen[level][m] = (n, w.count("1"), growth)
    print("Accepted canonical sources by depth", accepted)
    print("Competitors to growth paths", competitors)


if __name__ == "__main__":
    table()
    examples()
    scan(16384, 10)
