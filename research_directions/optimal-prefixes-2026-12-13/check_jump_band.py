"""Independent finite check of the growth words and the competing arms.

Use only integer arithmetic. The table in JumpBand.lean is checked
separately by Lean. Run with Python 3, without -O.
"""

from collections import Counter
from itertools import product


def affine(word):
    """Return (A,B,C) for (Ax+B)/C along the specified shortcut word."""
    a, b, c = 1, 0, 1
    for bit in word:
        if bit:
            a, b = 3*a, 3*b+c
        c *= 2
    return a, b, c


def jumps():
    for length, odds in [(1, 1), (3, 2), (6, 4), (11, 7)]:
        for w in product((0, 1), repeat=length):
            if sum(w) != odds:
                continue
            if all(5*sum(w[:i])-3*i >= 5*odds-3*length
                   for i in range(1, length+1)):
                yield w


def rival(w):
    """Seek a competitor m = b + d q for every x = r + 2^t q, q >= 0."""
    a, offset, c = affine(w)
    r = (-offset * pow(a, -1, c)) % c
    y = (a*r+offset)//c
    assert c*y == a*r+offset
    assert 2048*y >= 2187*r+1024 and 2048*a >= 2187*c
    if len(w) < 11:
        assert 8*y >= 9*r+5 and 8*a >= 9*c
    for u in range(1, 11):
        for v in product((0, 1), repeat=u):
            p, f, g = affine(v)
            if a % p or (g*y-f) % p:
                continue
            b, d = (g*y-f)//p, g*(a//p)
            if 0 < b < r and d <= c and 9*b+5 <= 8*y and 9*d <= 8*a:
                assert p*b+f == g*y and p*d == g*a
                return r, (u, b, d)
    return r, None


def main():
    words = list(jumps())
    assert Counter(map(len, words)) == {1: 1, 3: 1, 6: 2, 11: 23}
    remaining = []
    for word in words:
        r, competitor = rival(word)
        if competitor is None:
            remaining.append((len(word), r))
        print(''.join(map(str, word)), r, competitor)
    assert sorted(remaining) == [(1, 1), (3, 3), (6, 7)] + [
        (11, r) for r in (191, 303, 927, 935, 1095, 2031)]
    print('27 growth patterns, 18 competitors, 3 short gains, 6 long cases')


if __name__ == '__main__':
    main()
