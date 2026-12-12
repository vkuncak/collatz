#!/usr/bin/env python3
"""Finite cross-checks for INVERSE.md. Run with Python 3 and assertions enabled."""

from fractions import Fraction


RESIDUES = tuple(20 * 2**i % 27 for i in range(18))
INDEX = {r: i for i, r in enumerate(RESIDUES)}
ALLOWED = (0, 2, 6, 8, 12, 14)


def forward(x):
    """Actual first landing, number of odd inputs, length."""
    odd = 0
    for length in range(1, 10001):
        odd += x % 2
        x = (3 * x + 1) // 2 if x % 2 else x // 2
        if x == 1 or x % 27 == 20:
            return x, odd, length
    raise AssertionError("test search bound exhausted")


def terminal(x):
    if x in (1, 2, 4, 8, 16, 32, 64, 128, 5, 10, 20):
        return True
    while x % 2 == 0:
        x //= 2
    return x in (3, 21)


def construct(y, k):
    v = y
    for _ in range(k):
        i = INDEX[v % 27]
        assert i <= 11
        u = v << (12 - i)
        assert u % 81 in (2, 29, 56)
        if u % 81 == 56:
            u *= 4
        v = (2 * u - 1) // 3
    return v << (18 - INDEX[v % 27])


def children(v):
    i = INDEX[v % 27]
    for j in ALLOWED:
        if j >= i:
            yield ((v << (j - i + 1)) - 1) // 3


def count(y, k):
    """Only call with k>=1. Index zero is admissible at the root."""
    if k == 1:
        return sum(1 for _ in children(y))
    return sum(count(w, k - 1) for w in children(y) if w % 27 != 20)


def enumerate_inputs(y, k):
    """Independent recursion by single reverse steps, for small k."""
    def predecessors(v, remaining):
        if v % 27 == 20:
            if remaining == 0:
                yield v
            return
        yield from extend(v, remaining)

    def extend(v, remaining):
        yield from predecessors(2 * v, remaining)
        if remaining and v % 3 == 2:
            odd = (2 * v - 1) // 3
            if odd % 3:
                yield from predecessors(odd, remaining - 1)

    yield from extend(y, k)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks")
    assert len(INDEX) == 18
    assert tuple(i for i, r in enumerate(RESIDUES) if r % 3 == 2 and r % 9 != 5) == ALLOWED
    for x in range(1, 100001):
        assert (forward(x)[0] == 1) == terminal(x)
    print("Terminal fibre verified for inputs 1 through 100000")
    for y in range(20, 20 + 27 * 81, 27):
        for k in range(65):
            x = construct(y, k)
            assert x % 27 == 20
            assert x * 3**k <= (y << (18 + 8 * k))
            assert forward(x)[:2] == (y, k)
        for k in range(5):
            sources = list(enumerate_inputs(y, k))
            assert len(sources) == len(set(sources)) == (count(y, k) if k else 1)
            assert all(forward(x)[:2] == (y, k) for x in sources)
    print("81 targets: construction through k=64, independent enumeration through k=4")
    table = ((1, 2, 15, 6, 5, 4), (13, 8, 9, 12, 17, 10), (7, 14, 3, 0, 11, 16))
    assert tuple(tuple(INDEX[v % 27] for v in children(y)) for y in (20, 47, 74)) == table
    assert tuple(count(y, 2) for y in (20, 47, 74)) == (22, 10, 10)
    for k in range(1, 9):
        n = 3**(k - 1)
        total = sum(count(20 + 27 * i, k) for i in range(n))
        expected = Fraction(18, 5) * (2**k - Fraction(1, 3**k))
        assert Fraction(total, n) == expected
        print(f"k={k}, targets={n}, mean={expected}")


if __name__ == "__main__":
    main()
