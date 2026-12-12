"""New finite parts for DELAYS.md, with the existing residue weights and large windows."""
from collections import defaultdict
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

previous = Path(__file__).resolve().parent.parent / "survivor-constraints-2026-12-12"
sys.path.insert(0, str(previous))
from check_density import POWER, WEIGHT, large_windows, verify_weights  # noqa: E402

LAMBDA = Q(3**62, 2**97)


def negative_path(m, e):
    """Can -m reach -1 with exactly e halvings? Ignore the odd budget."""
    while m > 1:
        if m > 2**e:
            return False
        if m % 2:
            m = (3*m-1)//2
        else:
            if not e:
                return False
            m //= 2
            e -= 1
    return e == 0


def unit(s):
    return s.numerator % 3 != 0 and s.denominator % 3 != 0


def weight(j, k):
    return 2*j-8-3*k


def initial():
    roots = defaultdict(set)
    pairs = set()
    short = 0
    for j in range(15):
        pairs = {(s*2, k) for s, k in pairs} | {
            ((s*2-17)/3, k+1) for s, k in pairs if unit((s*2-17)/3)}
        for m in range(1, 2**j+1):
            if negative_path(m, j):
                s = Q(4311*2**j, 128)-17*m
                if unit(s):
                    pairs.add((s, 0))
        if j == 7:
            for s, k in pairs:
                assert s.denominator == 1
                roots[int(s)].add(k)
        if j < 14:
            for s, k in pairs:
                if (s-340).numerator % 27 == 0:
                    rho = LAMBDA*Q(2**j, 3**k)
                    assert rho > 1 and rho*(100+Q(65, 17))+s/17 >= 100
                    short += 1
    for s, k in pairs:
        w = weight(14, k)
        assert w >= -2
        bound = 268 if s < 0 else 540
        assert s*s <= bound**2 * Q(2)**w
    print("Depth 7 pairs, depth 14 pairs, short tests:",
          sum(map(len, roots.values())), len(pairs), short)
    assert len(pairs) == 304 and sum(map(len, roots.values())) == 16
    assert 8*268**2 < (3*268-34)**2 and Q(4311, 8) < 540
    assert Q(65, 17)+Q(4311, 2176)/LAMBDA < 5
    assert LAMBDA*Q(2**16, 3**8) > 24
    return roots


def root_hits(s, roots):
    """Yield (depth, weight, cycle length, weight gain), allowing late entries."""
    seen = {}
    t = k = 0
    while s not in seen:
        assert t < 10000
        seen[s] = t, k
        k += s % 2
        t += 1
        s = (3*s+17)//2 if s % 2 else s//2
    mu, first = seen[s]
    period = t-mu
    gain = 2*period-3*(k-first)
    for v, (time, count) in seen.items():
        cycle = time >= mu
        p, inc = (period, gain) if cycle else (0, 0)
        for odd in roots.get(v, ()):
            yield time+7, weight(time+7, count+odd), p, inc
        # For later entry depths allow every m in the interval, even
        # without testing its negative orbit. The bound terminates the loop.
        j = 8
        while 2135*2**(j-7) <= v:
            diff = 4311*2**(j-7)-v
            if diff > 0 and diff % 17 == 0:
                yield time+j, weight(time+j, count), p, inc
            j += 1


def obstruction(roots):
    records = set()
    for s in range(-540, 541):
        if s % 3 == 0:
            continue
        for j, w, p, inc in root_hits(s, roots):
            assert inc >= 0
            while w <= 0:
                arbitrarily_late = p > 0 and inc == 0
                if j >= 15 or arbitrarily_late:
                    assert w != -3 or abs(s) > 201
                if (j >= 14 or arbitrarily_late) and -2 <= w and (s-340) % 27 == 0:
                    records.add((s, j, w, p if arbitrarily_late else 0))
                if not inc:
                    break
                j += p
                w += inc
    assert records == {(-173, 16, 0, 0), (-65, 7, 0, 6)}
    print("Terminal records:", sorted(records))


def possible(s, D, roots):
    for j, w, p, inc in root_hits(s, roots):
        assert inc >= 0
        gap = 3*D-w
        if inc:
            if gap < 0 or gap % inc:
                continue
            j += gap//inc*p
        elif gap:
            continue
        elif p:
            return True  # relaxation for zero weight cycles
        if j >= 97 and j % 6 == 1:
            return True
    return False


def counts(r, roots):
    low, high = -(880*2**r//POWER), 25*2**r//POWER
    tally = [0]*27
    for w in range(low+(low % 2 == 0), high+1, 2):
        if w % 3 == 0:
            continue
        n, ones = w, 0
        for _ in range(r):
            if n % 2:
                n = (3*n+1)//2
                ones += 1
            else:
                n //= 2
        D = ones-15
        if D < 0:
            continue
        a = 3**D
        if not 8*a <= n <= 25*a:
            continue
        s = 17*n-405*a
        if s*s <= 540**2 * 8**D and possible(s, D, roots):
            tally[w % 27] += 1
    return tally


def main():
    roots = initial()
    obstruction(roots)
    verify_weights()
    data = large_windows()
    for r in range(14, 36):
        data[r] = counts(r, roots)
    totals = [sum(data[r]) for r in sorted(data)]
    print("Cut counts for 14 through 40:", totals)
    assert totals == [0]*13 + [1, 3, 7, 13, 27, 65, 137, 265, 538,
                                24593, 50489, 102851, 208731, 422038]
    inv = Q(POWER, 2**41)
    tail = Q(sum(WEIGHT), WEIGHT[20])*(Q(905, 54)*2*inv + Q(4, 3)*inv**2)
    assert tail < Q(1554, 10**6)
    for u, limit in ((1, 8778), (2, 23059)):
        mass = Q(0)
        for r, tally in data.items():
            weighted = sum(c*WEIGHT[(i+9*u*2**r) % 27] for i, c in enumerate(tally))
            mass += Q(weighted*POWER**2, WEIGHT[20]*4**r)
        print("Unit", u, "ceilings in millionths", ceil(10**6*mass),
              ceil(10**6*(mass+tail)))
        assert mass+tail < Q(limit, 10**6)


if __name__ == "__main__":
    main()
