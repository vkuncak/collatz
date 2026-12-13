"""Exact examples for PEAKS.md. Run python3 -B check_peaks.py."""
from least import least_section
from two import least_two

if not __debug__:
    raise RuntimeError("Enable assertions")


def tail(a, bits):
    """One step after the first landing, reduced modulo 2^bits."""
    return (pow(729, a, 1 << (bits+3))-1)//8


def lift(start, bits, target):
    """Choose a in [start, start+2^bits) one bit at a time."""
    a = start
    for i in range(bits):
        if tail(a, i+1) != target % (2 << i):
            a += 1 << i
    assert start <= a < start+(1 << bits) and tail(a, bits) == target % (1 << bits)
    return a


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def check(a):
    m = 6*a-2
    x = 3*(1 << m)-1
    y = (729**a-1)//4
    u = y//2
    r = ((u+1) & -(u+1)).bit_length()-1
    assert r >= 3
    v = (3**r)*((u+1) >> r)-1
    b = (v//2) % 2
    z = step(step(v))
    first = "1"*m+"01"
    second = "0"+"1"*r+"0"+str(b)
    assert least_section(y//27) == (x, first)
    assert least_section(z//27) == (y, second)
    assert least_two(z) == (x, y)
    if r >= 6:
        assert x < y < z
    n = x
    for i, bit in enumerate(first+second):
        assert n % 2 == int(bit) and n > 1
        assert (n % 27 == 20) == (i in (0, len(first)))
        if i == m:
            assert n == 3**(m+1)-1
        if i == m+3+r:
            assert n == v
        n = step(n)
    assert n == z and z % 27 == 20
    return m, r, b


if __name__ == "__main__":
    for bits in range(11):
        assert len({tail(a, bits) for a in range(1, (1 << bits)+1)}) == 1 << bits
    for r in (3, 4, 6, 9, 10, 12):
        a = lift(1, r+1, (1 << r)-1)
        m, actual, b = check(a)
        assert r == actual
        print("a", a, "climbs", m, r, "last bit", b)
    for r in (20, 100, 256):
        lift(1 << (r+1), r+1, (1 << r)-1)
    print("Modular construction checked through a requested second climb of 256 steps")
