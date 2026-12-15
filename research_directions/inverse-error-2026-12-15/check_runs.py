"""Cross-check Chapter 41 with forward scans and inverse integer trees.

Use Python 3 without -O. The first test does not assume that a record
is attained on the last row. The number of rows includes the zero row.
"""

from functools import lru_cache

BITS = 15
STEPS = 30
LIMIT = 13


@lru_cache(maxsize=100_000)
def profile(t, y):
    """2**t times the best multiplier of a visit in at most t steps."""
    if t == 0:
        return 1
    best = max(2**t, profile(t - 1, 2 * y))
    if y % 3 == 2:
        best = max(best, 3 * profile(t - 1, (2 * y - 1) // 3))
    return best


def path(x):
    row = [x]
    for _ in range(STEPS):
        x = (3 * x + 1) // 2 if x % 2 else x // 2
        row.append(x)
    return row


def run(columns, n, k):
    """Count consecutive missed records from step k+2, capped at LIMIT+1."""
    start = k + 2
    previous = max(columns[:start])
    for i in range(LIMIT + 1):
        t = start + i
        y = columns[t]
        if y <= previous or 2**t * y < n * profile(t, y):
            return i
        previous = y
    return LIMIT + 1


def calculated(n):
    a = (n & -n).bit_length() - 1
    m = n >> a
    r = m.bit_length() - 1
    if a < 2 or 3 * m < 2 ** (r + 2):
        return 0
    z = 3**a * m + 1
    return max(0, min(LIMIT + 1, (z & -z).bit_length() - r - 2))


def candidates(k, length):
    """Independently use modular inverses in place of binaryRoot."""
    t = k + 1 + length
    roots = (2**a * (-pow(3**a, -1, 2**(t - a)) % 2**(t - a))
             for a in range(k + 2))
    return sorted(n for n in roots if 2 ** (k + 2) <= 3 * n and n < 2 ** (k + 1))


def main():
    assert __debug__ and BITS + 1 + LIMIT <= STEPS
    columns = [0] * (STEPS + 1)
    hits = []
    checked = 0
    compared = 0
    for n in range(1, 2**BITS + 1):
        x = n - 1
        row = path(x)
        columns = list(map(max, columns, row))
        k = n.bit_length() - 1
        missed = run(columns, n, k) if n < 2**BITS else 0
        if 2 <= n < 2**BITS:
            assert missed == calculated(n), n
            if missed:
                hits.append((n, missed))
            checked += 1
        if x < 2:
            continue
        k = x.bit_length() - 1
        for extra in range(2, LIMIT + 1):
            high = 2**extra * (row[k + 2 + extra] + 1) > 3 ** (k + extra)
            assert high == (n < 2**(k + 1) and missed >= extra + 1), (x, extra)
            compared += 1
    for k in range(1, BITS):
        for length in range(3, LIMIT + 2):
            expected = [n for n, c in hits if c >= length and n.bit_length() == k + 1]
            assert candidates(k, length) == expected, (k, length)
    print(f"Direct record and prediction checks at {checked} table sizes.")
    print(f"Single-column comparisons for {compared} pairs (start, extra steps).")
    print("Cutoffs and initial missed run lengths (capped at 14):", hits)
    sizes = candidates(22, 3)
    assert sizes == [7456540, 7643136]
    print("23-bit starts, three records. Cutoff, last start, height at time 26:")
    for n in sizes:
        print(n, n - 1, path(n - 1)[26])


if __name__ == "__main__":
    main()
