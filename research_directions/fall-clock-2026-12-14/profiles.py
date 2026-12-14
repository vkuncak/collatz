"""Finite inverse profiles and direct checks of the union of shortcut columns."""
from fractions import Fraction

from peaks import shortcut


def extend(t, p):
    """Input P_t on one full period. Return P_{t+1} on the next period."""
    n = 3**t
    assert n == len(p)
    q = [max(2 << t, p[2*y % n]) for y in range(3*n)]
    for k in range(n):
        q[3*k+2] = max(q[3*k+2], 3*p[(2*k+1) % n])
    assert all(q[i] >= 2*p[i % n] for i in range(3*n))
    return q


def check_union(N, t, p):
    """Run every row and compare the actual set, including time zero."""
    d = 1 << t
    assert N % d == 0
    row = list(range(N))
    union = set(row)
    for _ in range(t):
        row = [shortcut(x) for x in row]
        union.update(row)
    m = N//d
    predicted = {y for r, upper in enumerate(p) for y in range(r, m*upper, len(p))}
    assert union == predicted
    if N % (6**t) == 0:
        assert len(union) == N//(6**t) * sum(p)


def table():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    print("time mass denominator mean extra_at_2 extra_at_4")
    p = [1]
    last = Fraction(0)
    increment = Fraction(1)
    for t in range(13):
        if t <= 8:
            for m in (1, 3, 10, 31):
                check_union(m << t, t, p)
        if t <= 6:
            for m in (1, 2):
                check_union(m * 6**t, t, p)
        den = 6**t
        total = sum(p)
        mean = Fraction(total, den)
        assert 0 <= mean-last <= increment
        increment = mean-last
        last = mean
        excess = [sum(max(0, x-(s << t)) for x in p) for s in (2, 4)]
        print(t, total, den, *(f"{x/den:.10f}" for x in (total, *excess)))
        if t < 12:
            p = extend(t, p)


if __name__ == "__main__":
    table()
