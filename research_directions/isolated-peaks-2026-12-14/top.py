"""Count actual heights above a fraction of the maximum and compare with the digit calculation."""
from collections import Counter
from math import comb
from pathlib import Path
import runpy

fibers = runpy.run_path(str(Path(__file__).with_name("fibers.py")))


def column(t):
    values = Counter()
    for x in range(2**t, 2**(t+1)):
        for _ in range(t):
            x = (3*x+1)//2 if x % 2 else x//2
        values[x] += 1
    assert max(values)+1 == 2*3**t
    return values


def rows(t, d):
    return sum(comb(t, i) for i in range(d+1))


def counts(t, d, polys):
    v = 0
    a = 0
    for i in range(d+1):
        u = sum(fibers["histogram"](polys[i], i, t-i).values())
        v += u
        if i:
            gap = 1+comb(t-1, i)-u
            assert gap >= 0
            a += gap
    h = rows(t, d)
    lost = h-v
    assert lost+d == rows(t-1, d-1)+a
    assert (a == 0) == (d <= 3 or t <= 6)
    if d >= 4 and t >= d+3:
        assert a >= comb(t-6, d-3)
    return h, v, lost, a


def main():
    polys = [fibers["numerators"](i) for i in range(9)]
    checked = 0
    for t in range(1, 17):
        col = column(t)
        shifted = max(col)+1
        if t == 16:
            print("t d marks distinct crossed_out correction")
        for d in range(min(t, len(polys))):
            h, v, lost, a = counts(t, d, polys)
            actual = [n for y, n in col.items() if 2*3**d*y >= shifted]
            assert sum(actual) == h and len(actual) == v and sum(n-1 for n in actual) == lost
            checked += 1
            if t == 16:
                print(t, d, h, v, lost, a)
    print("Checked directly through t=16:", checked, "thresholds")
    print("t d t*loss/marks t^3*correction/marks limits")
    for d in (4, 6, 8):
        for t in (100, 1000, 10**6):
            h, _, lost, a = counts(t, d, polys)
            print(t, d, f"{t*lost/h:.6f}", f"{t**3*a/h:.6f}", d, d*(d-1)*(d-2))


if __name__ == "__main__":
    main()
