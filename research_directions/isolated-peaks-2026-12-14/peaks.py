"""Small exact checks for Chapter 15, with the shortcut clock. Python 3."""

from math import isqrt


def row(x, n):
    y = x
    h = 0
    for _ in range(n):
        if y % 2:
            y = (3 * y + 1) // 2
            h += 1
        else:
            y //= 2
    return y, h


def scan(rows, n, r, factor):
    hits = []
    separate = {}
    broad = set()
    assert len(rows) == 2**n and isqrt(n)**2 == n
    width = 60 * isqrt(n)
    for x in range(r, len(rows) - r):
        y, h = rows[x]
        if any(y <= factor * rows[z][0] for z in range(x-r, x+r+1) if z != x):
            continue
        # Raise both sides to the tenth power, clearing any negative exponent.
        if (27*y)**10 * 3**width >= 3**(9*n) and y**10 < 3**(9*n+width):
            broad.add(y)
        if (10*h-9*n)**2 > 3600*n or 27*y < 3**h:
            continue
        hits.append(y)
        correction = 2**n * (y+1) - 3**h * (x+1)
        assert correction >= 0 and y < 3**h
        if correction <= r * 3**h:
            key = (y, h % 3)
            assert key not in separate
            separate[key] = x
    unique = list(dict.fromkeys(hits))
    assert set(unique) <= broad
    return unique, len(hits), len(broad), len(separate)


def main():
    print("n radius factor witnesses list band tagged distinct_square_sum / 10^n")
    for n in (4, 9, 16):
        rows = [row(x, n) for x in range(2**n)]
        assert sum(9**h for _, h in rows) == 10**n
        assert sum(9**h * (10*h-9*n)**2 for _, h in rows) == 9*n*10**n
        for r, factor in ((0, 1), (1, 3), (3, 1), (4, 10), (100, 3)):
            if 2*r >= len(rows):
                continue
            values, witnesses, broad, tagged = scan(rows, n, r, factor)
            print(n, r, factor, witnesses, len(values), broad, tagged,
                  sum(y*y for y in values), "/", 10**n)
            if (n, r, factor) == (4, 1, 3):
                assert values == [13, 17]


if __name__ == "__main__":
    main()
