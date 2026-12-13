"""Replay raw shortcut words and check both canonical predecessors."""
from functools import lru_cache


if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(None)
def record(n):
    if not n:
        return 0, ""
    x = 9*n - 1
    balance = 0
    word = []
    while x > 1 and balance < 1:
        bit = x % 2
        word.append(str(bit))
        balance += 2*bit - 1
        x = (3*x + 1)//2 if bit else x//2
    assert x == 1 or x % 9 == 8
    return (x+1)//9, "".join(word)


def first(m):
    if not m:
        return 0
    u = 2*m - 1
    power = 1
    while u % 3 == 0:
        u //= 3
        power *= 4
    return (power*u + 1)//3 if u % 3 == 2 else 0


def canonical(n):
    if not n:
        return False
    u = 3*n - 1
    return (u & -u).bit_length() % 2 == 1


def check(limit):
    fixed = image = 0
    reset_equal = []
    equal = []
    for n in range(1, limit+1):
        a, w1 = record(n)
        m, w2 = record(a)
        y, _ = record(m)
        c = first(a)
        b = first(m)
        d = first(b)
        v = first(first(y))
        assert d <= c <= n and record(d)[0] == b and record(b)[0] == m
        assert (d == n) == (canonical(n) and canonical(a))
        if d < n:
            assert 16*d <= 9*n + 3
        if m:
            assert d and canonical(d) and canonical(b)
            suffix = record(d)[1] + record(b)[1]
            assert (w1 + w2).endswith(suffix)
            prefix = (w1 + w2)[:-len(suffix)]
            assert prefix.count("1") == prefix.count("0")
        if a and c < n:
            p = first(c)
            assert p and record(p)[0] == c and 8*p <= 3*n + 1
            assert w1.endswith(record(p)[1] + record(c)[1])
        if first(first(n)):
            image += 1
            assert record(record(first(first(n)))[0])[0] == n
        if d == n:
            fixed += 1
            assert v <= a
            if v < a:
                assert 8*v <= 3*m + 1 and 32*v <= 27*n + 4 and 13*v <= 11*n
                if 13*v == 11*n:
                    reset_equal.append((n, v))
            if v <= n:
                assert 32*v <= 27*n + 7 and 27*v <= 23*n
                if 27*v == 23*n:
                    equal.append((n, v))
    assert reset_equal == [(52, 44)] and equal == [(27, 23)]
    print(f"n <= {limit}, fixed {fixed}, image {image}")
    print(f"reset equality {reset_equal}, overall equality {equal}")


if __name__ == "__main__":
    check(100000)
    for k in range(128):
        n = 59 + 2**15*k
        for _ in range(3):
            n = record(n)[0]
        assert n == 36 + 3**9*k and first(first(first(n))) == 0
    print("Third inverse fails on 128 lifts of 59")
