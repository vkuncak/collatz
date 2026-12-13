"""Rational upper bound for the cumulative correction on one simple orbit arc."""
from bisect import bisect_left
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(maxsize=16)
def tails(t, odd):
    """Entry j counts length-t words with more than j odd digits."""
    v = 1 << (t-odd)
    out = []
    coeff = 1
    for j in range(t+1):
        if j >= odd:
            v -= coeff
            coeff = coeff*(t-j)//(j+1-odd)
        out.append(v)
    return out


def finite(cut):
    grid = [2**71]
    bounds = [0]
    total = Q(0)
    for q in range(66, cut-2):
        for r in range(8, 16):
            x = 3*r*2**q
            if x <= grid[-1] or x > 3*2**cut:
                continue
            all_cap = odd_cap = x
            for t in range(q, q+6):
                levels = (x + 2**t - 1) >> t
                cap = levels - levels//3
                high_all, high_odd = tails(t, 0), tails(t, 1)
                for j in range(3*t//5 - 5, 63*t//100 + 1):
                    # 3^j*x/2^t + (3/2)^j, rounded upwards.
                    endpoint = (3**j * (x + 2**(t-j)) + 2**t-1) >> t
                    i = bisect_left(grid, endpoint)
                    if i == len(grid):
                        break
                    low = bounds[i] + t
                    all_cap = min(all_cap, low + cap*high_all[j])
                    odd_cap = min(odd_cap, low + cap*high_odd[j])
            total += Q(odd_cap, 3)*(Q(1, grid[-1])-Q(1, x))
            grid.append(x)
            bounds.append(all_cap)
    assert grid[-1] == 3*2**cut
    return total


if __name__ == "__main__":
    cut = 600
    partial = finite(cut)
    assert partial < Q(996, 10000)
    rho = Q(49, 50)
    assert 3**61 < (2*rho)**100
    assert Q(5, 2)**100 < (2*rho)**100 * Q(3, 2)**61
    tail = Q(7, 9)*rho**cut/(1-rho)
    assert tail < Q(3, 10000)
    assert partial + tail < Q(1, 10)
    assert 1/(1-Q(1, 10)) == Q(10, 9)
    assert Q(4, 3) / Q(10, 9) == Q(6, 5)
    print("Log correction < 1/10, product < 10/9, ratio > 6/5")
