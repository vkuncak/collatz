"""Exact table counts, sums and squares. No sampling or external packages."""
from fractions import Fraction


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def rows(n, t):
    """Independent direct enumeration with the earliest date in any row."""
    first = {}
    for x in range(n):
        for j in range(t+1):
            first[x] = min(j, first.get(x, t))
            x = T(x)
    return first


def weights(s):
    return len(s), sum(s), sum(x*x for x in s)


def prefixes(n, t, check=False):
    """Propagate only the fresh values. Repeats have no fresh successors."""
    seen, fresh = set(), set(range(n))
    direct = rows(n, t) if check else None
    sums = (0, 0, 0)
    result = []
    for j in range(t+1):
        if check:
            assert fresh == {y for y, i in direct.items() if i == j}
        sums = tuple(a+b for a, b in zip(sums, weights(fresh)))
        result.append(sums)
        seen.update(fresh)
        fresh = {T(x) for x in fresh} - seen
    assert result[-1] == weights(seen)
    if n == 2**t:
        assert max(seen) == 3**t-1
        if t:
            square = result[-1][2]
            assert 10**t <= 50*square and square <= 5*10**t
    return result


if __name__ == "__main__":
    cases = 0
    for t in range(7):
        for n in range(1, 2**(t+1)+4):
            prefixes(n, t, True)
            cases += 1
    print("direct comparisons including partial periods:", cases)
    print("N=16, column, count, sum, sum of squares")
    for i, line in enumerate(prefixes(16, 4)):
        print(i, *line)
    print("N=2^t, t, shares through t/2 at powers 0,1,2, squares/10^t, peak share of squares")
    for t in range(2, 21, 2):
        w = prefixes(2**t, t)
        shares = [Fraction(a, b) for a, b in zip(w[t//2], w[-1])]
        shares.append(Fraction(w[-1][2], 10**t))
        shares.append(Fraction((3**t-1)**2, w[-1][2]))
        # Only the displayed decimals are rounded.
        print(t, *[f"{float(q):.6f}" for q in shares])
