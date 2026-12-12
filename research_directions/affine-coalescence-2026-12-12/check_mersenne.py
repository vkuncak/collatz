"""Finite identities in the pointwise obstruction. Only small modular arithmetic."""

if not __debug__:
    raise RuntimeError("Run without -O")


def coefficients(a, steps):
    # T^steps(a-1) = (3^k a + c)/2^steps on this cylinder.
    k, c = 0, -1
    for t in range(steps):
        x, rem = divmod(3**k*a+c, 2**t)
        assert rem == 0
        if x % 2:
            k += 1
            c = 3*c+2**t
    return k, c


def table(a, steps):
    k, c = coefficients(a, steps)
    m = 2**steps
    rows = []
    for g in range(1, steps-k+1):
        l, f = coefficients(a*pow(3, -g, m) % m, steps)
        d = l-g-k
        if d >= 0:
            b, rem = divmod(3**d*(m+c)-f, m)
            assert rem == 0 and (b <= 0 or b > 2**d)
            rows.append((g, d, b))
    print("Depth, source pair, retained gaps:", steps, (k, c), rows)
    return rows


def z(j, bits):
    mod = 2**(59+bits)
    exponent = 2*pow(3, 4+(j << 54), mod)+1
    a = pow(3, exponent, mod)
    v, rem = divmod(3**19*a+1017098322077811559, 2**59)
    assert not rem
    return v % 2**bits


def main():
    assert 3**(20+48) > 2**(59+48)
    assert 3**163-1 > 2*3**59*2**107
    assert table(27, 6) == []
    assert table(3**7, 6) == []
    a = pow(3, 163, 2**59)
    assert coefficients(a, 59) == (19, 1017098322077811559)
    rows = table(a, 59)
    assert rows == [(g, 8, 18134) for g in (1, 2)] + [
        (g, 8, 18118) for g in range(3, 7)] + [
        (g, 1, 8) for g in (7, 8)] + [(g, 0, -1) for g in (9, 10)]
    # Demonstrate the construction of arbitrarily long delays.
    j = 0
    for n in range(1, 129):
        j, = (i for i in (j, j+2**(n-1)) if z(i, n) == 2**n-1)
        if n in (4, 18, 64, 128):
            print("Extra odd letters and class representative:", n, j)
    # The restricted initial states of the fixed gap-one comparison.
    for a, t, diff, offset in [(27, 6, 1, -2), (3**7, 6, 1, -1),
                                (3**163, 59, -8, -11573)]:
        x, y = a//3-1, a-1
        d = 1
        for _ in range(t):
            d += y % 2-x % 2
            x = (3*x+1)//2 if x % 2 else x//2
            y = (3*y+1)//2 if y % 2 else y//2
        assert diff == d and (y-3**d*x if d >= 0 else x-3**(-d)*y) == offset


if __name__ == "__main__":
    main()
