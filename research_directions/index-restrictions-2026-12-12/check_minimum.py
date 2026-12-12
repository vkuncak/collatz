#!/usr/bin/env python3
"""Exact checks for MINIMUM.md. Standard library only, no floating point tests."""

from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys


UNITS = [r for r in range(27) if r % 3]


def step(r, b):
    return (14 * (3**b * r + b)) % 27


BACK = {s: [(r, b) for r in UNITS for b in (0, 1) if step(r, b) == s]
        for s in UNITS}


def landing(y):
    x = y
    word = ""
    while True:
        b = x % 2
        x = (3**b * x + b) // 2
        word += str(b)
        if x == 1 or x % 27 == 20:
            return x, word


def expanding(depth, single):
    """Return sets of addresses by odd count and number of words per depth.

    The recursion stops as soon as a suffix expands between two visits to
    residue 20. In single mode it stops at *any* such visit.
    """
    classes = [set() for _ in range(depth + 1)]
    counts = Counter()
    max_steps = (3**depth).bit_length() - 1

    @cache
    def viable(r, t, j):
        if t > max_steps or j > depth or r not in BACK:
            return False
        if r == 20 and t and (single or 3**j > 2**t):
            return 3**j > 2**t
        return any(viable(p, t + 1, j + b) for p, b in BACK[r])

    def visit(v, t, j, k):
        # The affine inverse path sends k + 3^j m to v + 27*2^t m.
        r = v % 27
        if not viable(r, t, j):
            return
        if r == 20 and t and 3**j > 2**t:
            counts[j] += 1
            classes[j].add(k)
            if single:
                x, word = landing(v)
                assert v % 27 == 20 and 0 < v < x == 27*k + 20
                assert len(word) == t and word.count("1") == j
            return
        visit(2*v, t + 1, j, k)
        if j < depth and r % 3 == 2 and r % 9 != 5:
            for q in range(3):
                u = v + 27 * (2**t) * q
                visit((2*u - 1)//3, t + 1, j + 1, k + q * 3**j)

    visit(20, 0, 0, 0)
    return classes, counts


def disjoint(classes):
    """Remove narrower cylinders already covered at a smaller depth."""
    powers = [3**i for i in range(len(classes))]
    for j, values in enumerate(classes):
        classes[j] = {k for k in values
                      if all(k % powers[i] not in classes[i] for i in range(2, j))}
    return classes


def covered(classes, k):
    return any(k % (3**j) in values for j, values in enumerate(classes))


def sizes(classes):
    total = 0
    result = []
    for values in classes:
        total = 3 * total + len(values)
        result.append(total)
    return result


def one_jump():
    f = {r: v for v, group in [(2, (1, 7, 10, 16, 19, 25)),
                                (1, (2, 5, 11, 14, 20, 23)),
                                (0, (4, 8, 13, 17, 22)), (-1, (26,))]
         for r in group}
    for r in UNITS:
        for b in (0, 1):
            s = step(r, b)
            assert 2*b - 1 <= f[r] - f[s] + 2*(s == 20) + (r == s == 26)
    assert 100 * 3**20 < 97 * 2**32
    for j in range(20):
        assert 100 * 3**j < 97 * 2**((3**j).bit_length())
    for j in range(1, 19):
        t = (3**j).bit_length() - 1
        assert 3**j * 2**19 >= 3**12 * 2**t
    assert 82 * 98**255 < 100**255
    assert 98 * 3**12 < 100 * 2**19
    for y in range(20, 100000, 27):
        x, word = landing(y)
        assert 100*x < 98*y or 3**word.count("1") > 2**len(word)

    classes, counts = expanding(19, True)
    disjoint(classes)
    assert [len(c) for c in classes] == [
        0, 0, 1, 1, 3, 3, 7, 14, 13, 19, 14, 17, 18, 11, 9, 2, 2, 0, 0, 0]
    assert sizes(classes)[16] == 9334988
    assert all(covered(classes, k) for k in range((-3*pow(4, -1, 3**8)) % 3**8,
                                                 3**16, 3**8))
    assert sum(not covered(classes, k) for k in range((-3*pow(4, -1, 3**7)) % 3**7,
                                                      3**16, 3**7)) == 10
    assert all(k % 3 == 0 for c in classes[3:] for k in c)
    assert classes[2] == {8} and classes[16] == {9015360, 42367110}
    assert not covered(classes, 9015360 + 3**15)
    print("One jump:", sum(counts.values()), "expanding words through 19 odd steps,",
          sum(map(len, classes)), "disjoint classes covering 9334988 / 43046721")
    if "--list" in sys.argv:
        for j, values in enumerate(classes):
            if values:
                print(j, *sorted(values))
    return classes


def tail(depth, last, counts):
    """Count first expanding suffixes, with multiplicity, through time last."""
    d = {(20, 0): 1}
    words = Counter()
    powers = [3**i for i in range(last + 1)]
    for t in range(1, last + 1):
        next_d = {}
        for (r, j), n in d.items():
            for p, b in BACK[r]:
                i = j + b
                if p == 20 and powers[i] > 2**t:
                    words[i] += n
                else:
                    next_d[p, i] = next_d.get((p, i), 0) + n
        d = next_d
    assert all(words[j] == counts[j] for j in range(depth + 1))
    assert 3**5 < 2**8
    rho = Fraction(97, 100)
    assert Fraction(4, 3)**8 * Fraction(3, 5)**5 < rho**8
    return sum(Fraction(n, powers[j]) for j, n in words.items() if j > depth) + (
        rho**(last + 1) / (1 - rho))


def two_jumps():
    """Check the two-jump constructor on every class through depth six."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "landing-dynamics-2026-12-12"))
    from check_inverse import construct

    for n in range(7):
        for c in range(3**n):
            x0 = 27*c + 20
            z0 = construct(x0, n)
            target, word = landing(z0)
            g = len(word)
            assert target == x0 and word.count("1") == n and g <= 18 + 8*n
            v = max(4, 2*g - 3*n + 3)
            assert v+g <= 21*n + 57 and n+v-1 <= 14*n + 38
            assert 2**(g+v) < 3**(n+v-1)
            modulus = 3**(v-1)
            w0 = 7 * pow(2, 2-v, 9) % 9
            m0 = (3**(v-3) * w0 - (4*z0+1)//27) * pow(2, -g-2, modulus) % modulus
            for m in (m0, m0 + modulus):
                x = x0 + 27 * 3**n * m
                z = z0 + 27 * 2**g * m
                w, rem = divmod(4*z + 1, 3**v)
                assert rem == 0 and w % 9 == w0
                y = 3 * 2**(v-2) * w - 1
                assert 0 < y < x and y % 27 == 20
                assert landing(y) == (z, "1"*(v-2) + "01")
                assert landing(z) == (x, word)
    print("Two-jump construction checked in every ternary class through depth six")


def several_jumps():
    assert landing(27*117 + 20) == (27*198 + 20, "1101")
    assert landing(27*198 + 20) == (27*167 + 20, "01101")
    classes, counts = expanding(18, False)
    disjoint(classes)
    assert 167 in classes[6] and 167 % 9 == 5
    ns = sizes(classes)
    assert ns[6::2] == [154, 1541, 14425, 134532, 1231974, 11185745, 101168550]
    print("Any number of jumps. Covered through each odd depth")
    for j, n in enumerate(ns):
        if j >= 2:
            print(j, n, "/", 3**j)
    extra = tail(18, 450, counts)
    lo = Fraction(ns[18], 3**18)
    assert Fraction(2611, 10000) < lo < lo + extra < Fraction(2714, 10000)
    print("Infinite ternary mass strictly between 0.2611 and 0.2714")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")
    one_jump()
    if "--single" not in sys.argv:
        two_jumps()
        several_jumps()
