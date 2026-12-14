"""Intersection by the last step. Standard library, integer arithmetic.

Compute the whole series in the number of rises from the independently
implemented list counter. Also compare with direct enumeration through
16 steps. Coefficients in all lists have the lowest power first.
"""

from collections import defaultdict
from math import comb
from pathlib import Path
from runpy import run_path


counter = run_path(str(Path(__file__).with_name("fibers.py")))


def shifted(d):
    """Q_d(1-v) for the series Q_d(z)/(1-z)^(d+1) of distinct heights."""
    q = []
    for part in counter["numerators"](d).values():
        counter["accumulate"](q, part)
    return counter["trim"]([(-1)**j * sum(c*comb(i, j) for i, c in enumerate(q))
                            for j in range(len(q))])


def overlap(before, now, d):
    # The series of shared heights is (Q_(d-1)-Q_d)/(1-z)^d.
    # For d >= 2 its pole gives the degree plus one.
    delta = before.copy()
    counter["accumulate"](delta, now, scale=-1)
    i = next(i for i, c in enumerate(delta) if c)
    r = d-i-1
    assert delta[i] > 0 and r == (d-2)//4
    return r, delta


def coeff(delta, d, h):
    """Coefficient of z^h, including terms with a nonnegative power of 1-z."""
    return sum(c * (comb(h+d-j-1, h) if j < d else (-1)**h * comb(j-d, h))
               for j, c in enumerate(delta))


def by_steps(t):
    """A pair of final-step types at one height counts once."""
    seen = defaultdict(lambda: [set(), set()])
    for x in range(2**t, 2**(t+1)):
        y, d = x, 0
        for _ in range(t):
            rise = y % 2
            d += 1-rise
            y = (3*y+1)//2 if rise else y//2
        seen[d][rise].add(y)
    return {d: len(falls & rises) for d, (falls, rises) in seen.items()}


def main():
    last = 10
    data = {}
    before = shifted(1)
    print("d   degree   eventual coefficients of C(h+j,j), j=0,...,degree")
    for d in range(2, last+1):
        now = shifted(d)
        r, delta = overlap(before, now, d)
        data[d] = delta
        print(f"{d:2d}    {r}       {delta[:d][::-1][:r+1]}")
        before = now
    print("First eight coefficients at d=10 of Q(1-v):", before[:8])

    checked = 0
    for t in range(2, 17):
        actual = by_steps(t)
        for d in range(2, min(t, last)+1):
            assert coeff(data[d], d, t-d) == actual[d]
            checked += 1
    print("Checked against the two last-step sets:", checked, "layers through t=16")


if __name__ == "__main__":
    main()
