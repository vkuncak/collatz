"""Finite center checks for EARLY.md. Only rational arithmetic is used."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Do not disable proof checks with -O")

L = Q(81, 64)**15 * Q(9, 128)


def weight(j, k):
    return 2*(j-7) - 3*(k-2)


def unit(v):
    return v.numerator % 3 != 0 and v.denominator % 3 != 0


def shallow():
    # Overapproximate by all words that keep a 3-adic unit.
    paths = {(Q(2135, 2176), 0)}
    roots = {}
    short = 0
    for j in range(15):
        for v, k in paths:
            if j == 7:
                s = 17*v
                assert s.denominator == 1 and int(s) not in roots
                roots[int(s)] = k
            if j < 14 and (v-20).numerator % 27 == 0:
                slope = L * Q(2**j, 3**k)
                assert slope > Q(3, 2) and slope*(100+Q(65, 17))+v >= 100
                short += 1
            if j == 14:
                m = weight(j, k)
                assert m >= -2 and (17*v)**2 <= 268**2 * Q(2)**m
        if j < 14:
            paths = {(z, k+b) for v, k in paths
                     for b, z in enumerate((2*v, (2*v-1)/3)) if unit(z)}
    assert len(roots) == 11 and len(paths) == 86 and short == 16
    print("Depth 7 (numerator, odd count):", sorted(roots.items()))
    print("Depth 14:", len(paths), "short S tests:", short)
    return roots


def reverse_table(s, roots, cycles, exceptions):
    # For each root encounter, include its first visit and ALL repetitions.
    # A repeat has constant cost increment per circuit, evaluated below.
    seen = {}
    p, steps, odds = s, 0, 0
    while p not in seen:
        assert steps < 1000  # fail closed
        seen[p] = steps, odds
        bit = p % 2
        steps += 1
        odds += bit
        p = (3*p+17)//2 if bit else p//2
    mu, pre_odds = seen[p]
    period, count = steps-mu, odds-pre_odds
    for root, base_k in roots.items():
        if root not in seen:
            continue
        t, k = seen[root]
        j = t+7
        m = weight(j, k+base_k)
        periodic = t >= mu
        gain = 2*period - 3*count
        if periodic:
            cycles.add((root, period, count))
            assert gain >= 0
            if gain == 0:
                assert (root, period, count, base_k) == (-65, 6, 4, 2)
                assert m != -3 or abs(s) > 95
                if -2 <= m <= 0 and (s-340) % 27 == 0:
                    assert (s, j, m) == (-65, 7, 0)
                continue
        while m <= 0:
            if j >= 15 and abs(s) <= 95:
                assert m != -3
            if j >= 14 and -2 <= m <= 0 and (s-340) % 27 == 0:
                exceptions.add((s, j, m, root))
            if not periodic:
                break
            j += period
            m += gain
    return steps


def main():
    roots = shallow()
    cycles, exceptions = set(), set()
    lengths = [reverse_table(s, roots, cycles, exceptions)
               for s in range(-268, 269) if s % 3]
    assert cycles == {(-65, 6, 4), (1, 7, 2), (71, 31, 18)}
    assert exceptions == {(-173, 16, 0, -11)}
    assert L*Q(2**16, 3**8) > 24
    assert 8*268**2 < (3*268-34)**2
    assert 3**73 < 2**116
    print("Numerators:", len(lengths), "maximum steps to repeat:", max(lengths))
    print("Cyclic roots:", sorted(cycles), "isolated record:", sorted(exceptions))


if __name__ == "__main__":
    main()
