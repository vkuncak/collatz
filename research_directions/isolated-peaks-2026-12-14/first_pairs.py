"""Exact check of the aligned first-meeting recurrence."""
from collections import Counter

from word_selection import step


def direct(s):
    """Compare physical paths at their least binary representatives.

    Their endpoint progressions intersect iff the two least endpoints
    agree modulo the smaller period. Use that intersection to lift.
    """
    rows = []
    for x in range(1 << s):
        y, a = x, 0
        for _ in range(s):
            a += y % 2
            y = step(y)
        rows.append((x, a, y))

    counts = Counter()
    for x, a, y in rows:
        for u, b, v in rows:
            if (y - v) % (3 ** min(a, b)):
                continue
            # The larger period's first endpoint is a common residue.
            end = y if a >= b else v
            period = 3 ** max(a, b)
            if end < max(y, v):
                end += period
            i = x + ((end - y) // 3**a << s)
            j = u + ((end - v) // 3**b << s)
            offset = 3**a * i - 3**b * j
            for _ in range(s):
                if i == j:
                    break
                i, j = step(i), step(j)
            else:
                assert i == j == end
                counts[a, b, offset] += 1
    return counts


def extend(counts, n):
    """Prepend one pair of parities to each admissible suffix."""
    out = Counter()
    for (a, b, c), count in counts.items():
        for i in range(2):
            for j in range(2):
                if n == 1 and i == j:
                    continue
                d = 2*c + j*3**b - i*3**a
                if d % (3 ** min(a+i, b+j)):
                    continue
                assert (d % 2 == 0) == (i == j)
                out[a+i, b+j, d] += count
    return out


def audit(depth=16):
    counts = Counter({(0, 0, 0): 1})
    print("time | pairs | triples | max multiplicity | max geometric mass at p=9/10")
    for n in range(1, depth+1):
        counts = extend(counts, n)
        if n <= 8:
            assert counts == direct(n)
        # The pair weight is exactly 3^(a+b)/10^n.
        best = max(c * 3**(a+b) for (a, b, d), c in counts.items())
        assert best * 20**(20*n) <= 2 * ((20**20-1)*10)**n
        print(f"{n:4} | {counts.total():9} | {len(counts):8} | "
              f"{max(counts.values()):16} | {best}/{10**n}")


if __name__ == "__main__":
    audit()
