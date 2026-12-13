"""Replay record paths and independently check the balanced factorization."""
from fractions import Fraction as Q
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")


def step(v):
    return (3*v+1)//2 if v % 2 else v//2


def split(n):
    t = 3*n-1
    r = (t & -t).bit_length()-1
    return r//2, r % 2


def forward(n, word):
    v = 9*n-1
    for p in word:
        assert v > 1 and int(p) == v % 2
        v = step(v)
    assert v % 9 == 8
    return (v+1)//9


def raw(n, goal):
    """goal 1 for record, 0 for return to balance after reaching -2."""
    v = 9*n-1
    b, lowest, word = 0, 0, ""
    while v != 1:
        assert len(word) < 10000
        p = v % 2
        b += 2*p-1
        word += str(p)
        v = step(v)
        lowest = min(lowest, b)
        if b == goal and (goal == 1 or lowest <= -2):
            assert v % 9 == 8
            return (v+1)//9, word
        assert b <= 0
    return 0, word


def canonical(n):
    path = ""
    while n:
        s, a = split(n)
        if a == 0:
            break
        p, w = raw(n, 0)
        path += w
        if not p:
            return 0, path
        assert w.startswith("01"*s+"00") and w.endswith("11")
        assert 16*p <= 9*n+3 and 5*p <= 3*n
        n = p
    return n, path


def predecessor(m):
    u = 2*m-1
    s = 0
    while u % 3 == 0:
        u //= 3
        s += 1
    if u % 3 == 1:
        return 0
    return (1+(4**s)*u)//3


def replay(limit):
    cases = Counter()
    for n in range(1, limit+1):
        m, w = raw(n, 1)
        c, first = canonical(n)
        if c:
            s, a = split(c)
            assert a == 0 and w == first+"01"*s+"1"
            assert (2*m-1)*4**s == 3**s*(3*c-1)
            assert predecessor(m) == c <= n
        else:
            assert not m and w == first
        if n % 2 == 0:
            assert w == "1" and 2*m == 3*n
            cases["A"] += 1
        elif n % 8 == 7:
            assert w == "011" and 8*m == 9*n+1
            cases["B"] += 1
        else:
            assert 32*m <= 27*n+9 and 7*m <= 6*n
            cases["decrease"] += 1
        if c == n:
            p, last = canonical(m)
            if p <= n:
                assert 32*p <= 27*n+7 and 7*p <= 6*n
            else:
                assert p == m and (w == "1" or w == "011")
        v = predecessor(n)
        if v:
            assert raw(v, 1)[0] == n
    print("First", limit, "inputs", dict(cases))


def affine(word, start):
    # Check the affine formulas on two successive representatives.
    for n in (start, start+2**len(word)):
        m = forward(n, word)
        if word == "0011":
            assert 16*m == 9*n+3
        if word == "00111":
            assert 32*m == 27*n+9
        if word == "01011":
            assert 32*m == 27*n+7


def identity(start):
    n, v, count, odd = start, 9*start-1, 0, 0
    corr = Q(1)
    while n:
        m, word = raw(n, 1)
        if not m:
            break
        count += 1
        for p in word:
            if p == "1":
                odd += 1
                corr *= Q(3*v+1, 3*v)
            v = step(v)
        assert v == 9*m-1
        assert Q(v, 9*start-1) == 2**count*Q(3, 4)**odd*corr
        n = m


def growth_words(length):
    rows = [("", 0, 1)]
    for _ in range(length):
        result = []
        for suffix, c, modulus in rows:
            for letter, base, stride, a, b in (
                    ("A", 0, 2, 3, 0), ("B", 7, 8, 9, 8)):
                t = (c-b)*pow(a, -1, modulus) % modulus
                result.append((letter+suffix, base+stride*t, stride*modulus))
        rows = result
    for word, c, modulus in rows:
        assert modulus == 2**(word.count("A")+3*word.count("B"))
        n = c+modulus
        for letter in word:
            assert split(n)[1] == 0
            n, bits = raw(n, 1)
            assert bits == ("1" if letter == "A" else "011")
    print("Prescribed growth words checked", len(rows))


if __name__ == "__main__":
    assert Q(9, 11)**3 < Q(9, 16)
    assert Q(3, 2)*Q(9, 11)**3 < Q(27, 32)
    for n in range(3, 21, 2):
        assert 7*((27*n+9)//32) <= 6*n
    affine("0011", 5)
    affine("00111", 21)
    affine("01011", 27)
    assert canonical(21)[0] == 12 and raw(14, 1)[0] == 21
    assert canonical(23)[0] == 23 and raw(27, 1)[0] == 23
    for n in (5, 14, 21, 27, 97, 365, 4095):
        identity(n)
    replay(50000)
    growth_words(11)
