"""Combine the two exact congruence tests and generate a reduced finite list."""
from collections import Counter
from fractions import Fraction
from sys import argv

from check_density import BASE, MOD, SCALE, T, check_small, costs, counts
from check_three_cover import centers, exact
from check_rank import extra_indices, partner_formula

if not __debug__:
    raise RuntimeError("Use normal Python with assertions enabled")


def families(limit, label):
    """Generate (x, ternary parameter m, r, first landing) with x <= limit."""
    for r in range(6 + label, limit.bit_length()+1):
        modulus = 27 * 3**label
        power = 2**(r + 2*label)
        residue = (53 if label else 17) * pow(power, -1, modulus) % modulus
        w0, = [v for v in range(residue, 4*modulus, modulus) if v * 3**r % 4 == 3]
        scale = 3**(r+1)
        for w in range(w0, limit//(8*2**r)+2, 4*modulus):
            a = (w << r)-1
            u = (4*a-1)//3 if label else a
            x = 8*u
            if x > limit:
                break
            assert x % 27 == 20 and x % 16 == 8
            m, rem = divmod(a-(73 if label else 16), modulus)
            assert rem == 0 and m >= 0
            yield x, m, r, (scale*w-1)//4


def survivors(k, flags, horizon):
    """Yield (extra index, first violated clock or None) for every outlying partner.

    Time zero marks a ternary hit or the independently checked small range.
    """
    X = 27*k+20
    D = costs()
    for label in (0, 1):
        cover = flags[label]
        for x, m, r, z in families(X, label):
            i = (x//8-16)//27
            a, b, c = partner_formula('AB'[label], i)
            y, rem = divmod(a*x+b, c)
            assert rem == 0 and y%27 == 20 and y%8 and x < y <= 4*x+21
            if y <= X:
                continue
            if x < BASE or cover[m % len(cover)]:
                yield y//27, 0
                continue
            # This pointwise test uses actual values, retaining the original x.
            clock = r + 5 + 2*label
            v = z
            while clock <= horizon and D[v % MOD] * v >= SCALE*x:
                clock += 1
                v = T(v)
            yield y//27, (clock if clock <= horizon else None)


def finite(k, flags):
    horizons = (32, 64, 128, 256, 512)
    hits = Counter()
    early = set()
    remaining = []
    last = []
    for j, t in survivors(k, flags, horizons[-1]):
        if k < 10**6:
            assert j not in early
            early.add(j)
        assert k < j <= 4*k+3 and j%8 != 4
        hits[t] += 1
        if t is None or t > 256:
            last.append((j, t))
        if t is None:
            remaining.append(j)
    if k < 10**6:
        assert early == set(extra_indices(k))
    counts_at = [sum(hits.values())]
    for n in (0, *horizons):
        counts_at.append(sum(count for t, count in hits.items() if t is None or t > n))
    print('Prefix length', k+1, 'extras before filters, then at 0,32,64,128,256,512', *counts_at)
    expected = {10**6: [534,375,78,7,1,0,0], 10**8: [53549,38490,7044,938,41,0,0],
                10**9: [535515,385043,70775,9009,391,4,0]}
    if last:
        print('After 256 (partner index, elimination time)', sorted(last))
    if k+1 in expected:
        assert counts_at == expected[k+1]
    return remaining


def all_multiples():
    """Direct necessary test for a least failure at any positive multiple of four."""
    D = costs()
    # For the small inputs the inequality x <= 43*v needs a separate check.
    for k in range(4, 10**6, 4):
        x = 27*k+20
        if x >= 1204:
            break
        v = x
        for _ in range(1000):
            if v == 1:
                break
            v = T(v)
        assert v == 1
    hits = Counter()
    for k in range(4, 10**6, 4):
        x = 27*k+20
        if x < 1204:
            continue
        v = x
        for n in range(257):
            if D[v % MOD]*v < SCALE*x:
                hits[n] += 1
                break
            v = T(v)
        else:
            raise AssertionError(('uncovered index', k))
    assert max(hits) == 155
    counts = [sum(c for t, c in hits.items() if t > n) for n in (4,16,32,64,128,256)]
    assert counts == [161259,4114,981,138,6,0]
    print('All positive multiples of four below a million, after 4,16,32,64,128,256', *counts)


def joint(flags):
    depth = 256
    words = [dict(counts(depth, (row, None))) for row in 'AB']
    for n in (14, 20, 32, 64, 128, 256):
        value = sum(Fraction(words[i][n]+1, 2**(n-4)) *
                    Fraction(len(t)-sum(t), len(t)) for i,t in enumerate(flags))
        print('Depth', n, 'A', words[0][n], 'B', words[1][n],
              'relative proportion', float(value), 'reduction factor', float(Fraction(9,512)/value))
    assert sum(row[256] for row in words) == (
        575476892274754460813406247171078025411725306932713853241088995840095)
    assert value < Fraction(9, 512*326800)


if __name__ == '__main__':
    check_small()
    roots = centers()
    flags = [exact(row, roots) for row in (0, 1)]
    if '--counts' in argv or len(argv) == 1:
        joint(flags)
    if '--lists' in argv or len(argv) == 1:
        all_multiples()
        for length in (10**6, 10**8, 10**9):
            extra = finite(length-1, flags)
            if extra:
                print('First ten extra retained indices', sorted(extra)[:10])
