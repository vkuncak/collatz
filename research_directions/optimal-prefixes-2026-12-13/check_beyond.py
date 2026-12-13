"""Direct inverse tests, tail minimization and lifting after the input bits."""
from itertools import product


def numerator(w):
    D = 0
    for i, bit in enumerate(w):
        D = 3*D if bit else D + (1 << i)
    return D


def tail(u, A, size):
    x = 9*3**A*u-1
    w = []
    for _ in range(size):
        w.append(x % 2)
        x = (3*x+1)//2 if x % 2 else x//2
    return x, A + sum(w), w


def select(u, A, size):
    y, h, w = tail(u, A, size)
    d = w.count(0)
    assert not w[0] and A >= 3*d
    for B in range(A-d+1, A+1):
        z, k, v = tail(u, B, size)
        if (z, k) == (y, h):
            assert numerator(v) == numerator(w)
            assert B >= 3*v.count(0)
            return B, z, v
    raise AssertionError


def inverse(x, y, b, d):
    # Search through 2d zeros inclusive. Longer paths from a smaller
    # source are excluded by the shifted multiplier bound.
    stack = [(y, 0, 0)]
    hits = 0
    while stack:
        z, i, j = stack.pop()
        if i-j == b:
            assert z >= x and j >= d
            hits += (z == x and j == d)
        if j < 2*d:
            stack.append((2*z, i, j+1))
        if i < b+2*d and z % 3 == 2:
            stack.append(((2*z-1)//3, i+1, j))
    assert hits == 1


def lift(w, C):
    size = len(w)
    mod = 1 << size
    z = -numerator(w) * pow(45 * 3**sum(w), -1, mod) % mod
    assert z % 8 == 3
    A = 1
    for i in range(3, size):
        if (pow(3, A, 2 << i) - z) % (2 << i):
            A += 1 << (i-2)
    period = mod//4
    A = C + (A-C) % period
    assert C <= A < C+period
    x = (45*pow(3, A, mod)-1) % mod
    for bit in w:
        assert x % 2 == bit
        x = (3*x+1)//2 if bit else x//2
    return A


def main():
    count = changes = trees = factors = 0
    for size in range(1, 11):
        A = 3*size
        best = {}
        for v in product((0, 1), repeat=size):
            D = numerator(v)
            best[D] = min(best.get(D, size), v.count(0))
        for u in range(1, 32, 2):
            B, y, v = select(u, A, size)
            d = v.count(0)
            assert d == best[numerator(v)]
            count += 1
            changes += (B < A)
            if size <= 6 and d <= 4:
                inverse(9*(u << B)-1, y, B+size-2*d, d)
                trees += 1
    assert select(1, 30, 10)[0] == 27
    for s in range(6, 13):
        A = (1 << (s-2))-1
        size = A//3+s//2
        assert tail(1, A, s)[2] == [i % 2 for i in range(s)]
        B, _, _ = select(1, A, size)
        assert 3*(B+size) >= 4*(B+1)+3*(s//2-2)
    for m in range(1, 9):
        for u in product((0, 1), repeat=m):
            w = (0,) + (1,)*(2*m+1) + u + (1,)*(m+1)
            assert len(w) == 4*m+3 and numerator(w) < 3**(1+sum(w))
            A = lift(w, 3*(m+1))
            assert A+2*m+2 > A+3
            factors += 1
    print(f"{count} minima, {changes} changed exponents, {trees} inverse trees, "
          f"7 longer examples, {factors} prescribed factors")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
