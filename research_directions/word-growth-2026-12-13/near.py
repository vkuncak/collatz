"""Replay the single-fall formula and the overlapping digit count. Standard library only."""

from itertools import combinations


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def candidates(k, s):
    """All one-fall starts in [2^(k-1),2^k), ordered by r=k-a."""
    for r in range(k + 1):
        d = -pow(3, r - k, 1 << (r + s)) % (1 << (r + s))
        x = (d << (k - r)) - 1
        if 1 << (k - 1) <= x < 1 << k:
            yield x


def check_small():
    for k in range(1, 16):
        runs = [(x, x, 0) for x in range(1 << (k - 1), 1 << k)]
        for t in range(1, k + 8):
            runs = [(x, step(y), e + (y % 2 == 0)) for x, y, e in runs]
            best = max(y for _, y, _ in runs)
            leaders = [x for x, y, _ in runs if y == best]
            if t <= k:
                assert best + 1 == (3 ** t << (k - t))
                continue
            s = t - k
            assert (best + 1) << s <= 3 ** (s - 1) * (3 ** k + 1)
            single = list(candidates(k, s))
            assert sorted(single) == [x for x, _, e in runs if e == 1]
            if single and k >= 3:
                assert leaders == [max(single)]
            b = min(e for _, _, e in runs)
            if 0 < b <= k - 2:
                z = max(x for x, _, e in runs if e == b)
                assert all(z + 2 - (1 << b) <= x <= z for x in leaders)
    print("Direct orbit checks passed for 1 <= k <= 15 and 1 <= t <= k+7.")


def statistics(H, g, s):
    """Pack the hit sets in one integer per test for exact intersections."""
    L = g + s
    B = 1 << L
    size = 1 << H
    assert g >= 2 and s >= 1 and L < H and H + 2 - s <= size
    tests = []
    for r in range(g + 3, H + 3 - s):
        low = 1 << (r - g - 2)
        period = B * low
        modulus = 1 << (r + s)
        d = -pow(3, r - size, modulus) % modulus
        inc = pow(3, -1, modulus)
        mask = bytearray(size // 8)
        chosen = [None] * low
        for i in range(period):
            if (1 << r) - (1 << (r - g)) < d < 1 << r:
                assert chosen[i % low] is None
                chosen[i % low] = i // low
                for j in range(i, size, period):
                    mask[j // 8] |= 1 << (j % 8)
            d = d * inc % modulus
        assert None not in chosen
        tests.append(int.from_bytes(mask, byteorder="little"))
    m = H - L
    assert len(tests) == m
    hit = 0
    pairs = 0
    for E in tests:
        assert E.bit_count() * B == size
        hit |= E
    for (i, Ei), (j, Ej) in combinations(enumerate(tests), 2):
        gap = j - i
        num = (Ei & Ej).bit_count()
        pairs += num
        if gap >= L:
            assert num * B ** 2 == size
        else:
            assert num * B * (1 << gap) <= size
        if 3 ** gap <= 1 << max(g, s):
            assert num == 0
    zero = size - hit.bit_count()
    blocks = (H - 1) // (2 * L)
    assert zero * (2 * B) ** blocks <= size * (2 * B - L) ** blocks
    print(f"{H:2} {g:2} {s:2} {m:3} {m*size//B:8} {pairs:8} {zero:8} {size:8}")


if __name__ == "__main__":
    check_small()
    print(" H  g  s   m     hits    pairs   misses   lengths")
    for scale in (8, 12, 16, 20):
        for precision, offset in ((2, 1), (2, 2), (3, 1), (2, 4), (4, 3)):
            statistics(scale, precision, offset)
