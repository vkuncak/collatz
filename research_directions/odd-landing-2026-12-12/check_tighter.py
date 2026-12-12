"""Pull the 134 classes from MINIMUM.md back to the representatives of UNIVERSAL.md."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from math import lcm
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

old = (Path(sys.argv[1]) if len(sys.argv) == 2 else
       Path(__file__).resolve().parents[1] / "index-restrictions-2026-12-12/check_minimum.py")
spec = spec_from_file_location("minimum", old)
minimum = module_from_spec(spec)
spec.loader.exec_module(minimum)


def rows(classes, r, b):
    """m modulo powers of 3, conditional on fixed r and b."""
    d = r+b
    for t, residues in enumerate(classes):
        g = 3**min(t, d+1)
        modulus = 3**t//g
        for c in sorted(residues):
            rhs = (4*c+3)*2**r-2*3**d
            if rhs % g == 0:
                yield modulus, (rhs//g) % modulus


def cells(classes):
    """Disjoint congruences (modulus, residue) in m, j=128m+83."""
    for r in range(8):
        mass = []
        p = 2**(r+2)
        for b in (0, 1):
            a = ((2**r*3**(r+b+1)-2)*pow(3, -1, p)) % p
            if r+b >= 8:
                found = [(1, 0)]
            else:
                found = list(rows(classes, r, b))
            mass.append(sum((Q(1, t) for t, _ in found), Q(0)))
            for t, c in found:
                yield p*t, a+p*((c-a)*pow(p, -1, t) % t)
        print(r, *mass)
    # All m for which 256 divides 3m+2 have d >= 8.
    yield 256, (-2*pow(3, -1, 256)) % 256


def image(k):
    n = 27*k+20
    while True:
        n = (3*n+1)//2 if n % 2 else n//2
        if n == 1 or n % 27 == 20:
            return n//27


def canonical(f):
    w, r = 4*f+3, 0
    while w % 3 == 0:
        w //= 3
        r += 1
    if (w << r) % 3 != 2:
        r -= 1
    assert r >= 0
    return 128*(((w << r)-2)//3)+83


def examples(data, top=200000):
    # Direct positive-index comparison, independent of either residue calculation.
    seen = bytearray(top+1)
    for k in range(1, top+1):
        f = image(k)
        if k <= f <= top:
            seen[f] = 1
    for f in range(top+1):
        if f % 3 == 1:
            assert not seen[f]
        else:
            j = canonical(f)
            assert j % 128 == 83 and image(j) == f
            assert seen[f] == data[(j//128) % len(data)]
    print("Direct comparison through output index", top)


def verify():
    classes = minimum.one_jump()
    found = list(cells(classes))
    period = lcm(*(p for p, c in found))
    assert period == 2**9*3**8
    data = bytearray(period)
    for p, c in found:
        assert 0 <= c < p and not any(data[c::p])
        data[c::p] = bytes([1])*(period//p)
    assert sum(data) == 1181079
    assert data[:-period//2] != data[period//2:]
    assert data[:-period//3] != data[period//3:]
    density = sum(Q(1, p) for p, _ in found)
    assert density == Q(sum(data), period) == Q(131231, 373248)
    assert density/128 == Q(131231, 47775744)
    print(len(found), "disjoint classes,", sum(data), "parameters out of", period)
    print("Density among indices", density/128, "with least period", 128*period)
    examples(data)


if __name__ == "__main__":
    verify()
