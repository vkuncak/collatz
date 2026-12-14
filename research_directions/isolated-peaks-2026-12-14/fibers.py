"""Exact height multiplicities for each fixed fall count.

The polynomial coefficients below are in ascending order. The series
variable z counts rises, not total steps. Standard library, Python 3.
"""

from collections import Counter, defaultdict
from math import comb


def advance(vector, digit):
    """Read a digit from the last rise toward the first.

    A state (s, q) is the previous rival digit (initially d) and
    the signed carry (initially 0). Keep one entry per path.
    """
    paths = []
    for ceiling, carry in vector:
        for b in range(ceiling + 1):
            q, remainder = divmod(2**digit - 2**b + 2*carry, 3)
            if remainder == 0:
                paths.append((b, q))
    # Sorting identifies vectors reached in a different order.
    # No duplicate path is discarded.
    assert paths
    return tuple(sorted(paths))


def accumulate(dst, src, shift=0, scale=1):
    if len(dst) < shift + len(src):
        dst.extend([0] * (shift + len(src) - len(dst)))
    for i, c in enumerate(src):
        dst[i+shift] += scale*c


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def one_block(states, digit, cap):
    """Add all possible lengths of this block. Clear one factor 1-z."""
    result = defaultdict(list)
    for vector, p in states.items():
        for n in range(cap+1):
            nxt = advance(vector, digit)
            accumulate(result[vector], p, n)
            if vector == nxt:
                # The entire remaining geometric series gives z^n.
                break
            # A single length n gives z^n * (1-z).
            accumulate(result[vector], p, n+1, -1)
            vector = nxt
        else:
            raise AssertionError("transition failed to stabilize by the cap")
    return {v: p for v, p in result.items() if trim(p)}


def numerators(d):
    """For each positive k return (1-z)^(d+1) times the k-fold series."""
    assert d >= 0
    states = {((d, 0),): [1]}
    for a in range(d, -1, -1):
        states = one_block(states, a, (d+1)*(d+2))
    by_size = defaultdict(list)
    for v, p in states.items():
        accumulate(by_size[len(v)], p)
    # The DP counts words. Divide by the number of witnesses
    # to count each height exactly once.
    result = {}
    check = []
    for k, p in sorted(by_size.items()):
        if not trim(p):
            continue
        assert all(c % k == 0 for c in p)
        result[k] = [c//k for c in p]
        accumulate(check, result[k], scale=k)
    # Weighted by multiplicity all words return, i.e. 1/(1-z)^(d+1).
    assert trim(check) == [1]
    return result


def coefficient(p, d, h):
    """Coefficient of z^h in p(z)/(1-z)^(d+1), including small h."""
    return sum(c * comb(h-i+d, d) for i, c in enumerate(p) if i <= h)


def histogram(polys, d, h):
    return Counter({k: coefficient(p, d, h) for k, p in polys.items()})


def direct(t):
    """Independent shortcut enumeration in [2^t, 2^(t+1))."""
    counts = defaultdict(Counter)
    for x in range(2**t, 2**(t+1)):
        y, d = x, 0
        for _ in range(t):
            if y % 2:
                y = (3*y+1)//2
            else:
                y //= 2
                d += 1
        counts[d][y] += 1
    return {d: Counter(c.values()) for d, c in counts.items()}


def main():
    polys = [numerators(d) for d in range(9)]
    checked = 0
    for t in range(17):
        observed = direct(t)
        for d in range(min(8, t)+1):
            predicted = histogram(polys[d], d, t-d)
            assert all(a >= 0 for a in predicted.values())
            assert +predicted == observed[d]
            checked += 1
    print("Checked against direct enumeration:", checked, "layers through t=16")
    for d, data in enumerate(polys):
        total = []
        for p in data.values():
            accumulate(total, p)
        print(f"\nd={d} distinct numerator = {trim(total)}")
        print("largest multiplicity over all rise counts =", max(data))
        if d <= 4:
            for k, p in data.items():
                print(f"  multiplicity {k} numerator = {p}")
        h = 10**6
        numbers = histogram(data, d, h)
        assert sum(k*n for k, n in numbers.items()) == comb(h+d, d)
        print("distinct at h=1000000 =", sum(numbers.values()))


if __name__ == "__main__":
    main()
