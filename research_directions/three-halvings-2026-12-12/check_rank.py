"""Check the inverse table in RANK.md and replay examples of the other branches."""
from collections import Counter
from fractions import Fraction as Q

WORDS = (
    'OEEEEEEO', 'OOO', 'EEEEEEOEEO', 'OEEEEEEO', 'OEEEEEEOOE',
    'OOEEEEEEO', 'OOOEE', 'OOEEEEOE', 'OEEEEEEOEEO',
)


def inverse(v, op):
    if op == 'E':
        return 2*v
    assert op == 'O' and v % 3 == 2
    return (2*v-1)//3


def table():
    slopes = set()
    assert len(WORDS) == 9
    for i, commands in enumerate(WORDS):
        start = a = 80 + 81*i
        b = 729
        for op in commands:
            assert a > 1 and a % 27 != 20 and b > 0 and b % 27 == 0
            a = inverse(a, op)
            if op == 'O':
                assert b % 3 == 0
                b = 2*b//3
            else:
                b *= 2
        assert a > 1 and a % 27 == 20 and b % 27 == 0
        assert 'O' in commands and not commands.endswith('EEE')
        assert a % 8 and b % (2*(a&-a)) == 0
        slope = Q(b, 729)
        assert a <= slope*start
        slopes.add(slope)
    assert max(slopes) == Q(1024, 9)
    print('Certified 9 lifts, maximal slope', max(slopes))


def right(v):
    w = v+1
    while w % 2 == 0:
        w = 3*w//2
    return w % 4 == 3


def partner(x):
    assert x % 16 == 8 and x % 27 == 20
    u = x//8
    if right(u):
        return 'right', 4*x+21
    if u % 4 == 3:
        p = 3*u-1
        if p % 8 == 0:
            return 'induction', partner(p)[1]
        return 'left', p
    assert u % 8 == 5
    c = (3*u+1)//8
    if right(c):
        return 'second right', 2*c+1
    if c % 2:
        return 'second left', (u-3)//2
    assert c % 4 == 0
    n = c//4
    y = n
    assert n % 81 == 80
    for op in WORDS[n//81 % 9]:
        y = inverse(y, op)
    return 'table', y


def landing(x):
    for _ in range(10000):
        x = (3*x+1)//2 if x % 2 else x//2
        if x == 1 or x % 27 == 20:
            return x
    raise AssertionError('example did not stop')


def examples():
    counts = Counter()
    for i in range(10000):
        x = 8*(43+54*i)
        branch, y = partner(x)
        counts[branch] += 1
        assert 0 < y <= 4*x+21 and y % 27 == 20 and y % 8
        assert landing(y) == landing(x)
    assert len(counts) == 6
    print('Example counts', dict(counts))


def partner_formula(row, i):
    """Return A, B, C such that m(x) = (Ax + B)/C, using FIBERS.md."""
    if row == 'B':
        return 9, 88, 8
    assert row == 'A'
    options = [
        (2, 3, 4, 7, 3),
        (1, 9, 16, 22, 9),
        (16, 27, 64, 70, 27),
        (34, 81, 256, 226, 81),
        (6, 9, 32, 53, 9),
        (4, 9, 32, 26, 9),
    ]
    matches = [(a, b, c) for r, p, a, b, c in options if i % p == r]
    assert len(matches) <= 1
    return matches[0] if matches else (4, 21, 1)


def extra_indices(k):
    """Generate the additional retained indices beyond k, in source order."""
    bound = 27*k+20
    for i in range(1, (bound//8-16)//27+1, 2):
        u = 16+27*i
        x = 8*u
        if u % 64 == 63 and right(u):
            row = 'A'
        elif u % 512 == 169 and right((3*u+1)//4):
            row = 'B'
        else:
            continue
        a, b, c = partner_formula(row, i)
        y, rem = divmod(a*x+b, c)
        assert rem == 0 and x < y <= 4*x+21 and y % 8 and y % 27 == 20
        if y > bound:
            yield y//27


def count():
    slopes = Counter()
    for i in range(81):
        a, b, c = partner_formula('A', i)
        slopes[Q(a, c)] += 1
    assert sorted(slopes.values()) == [1, 3, 9, 18, 23, 27]
    mean = sum(freq*(1-1/s) for s, freq in slopes.items())/81
    assert mean == Q(11083, 20736)
    assert mean/1024 + Q(1, 9*8192) == Q(11371, 21233664)
    k = 10**6-1
    extra = list(extra_indices(k))
    assert len(extra) == len(set(extra))
    assert all(k < j <= 4*k+3 and j % 8 != 4 for j in extra)
    print('Additional starts for the first million indices', len(extra))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert len({pow(2, e, 81) for e in range(54)}) == 54
    table()
    examples()
    count()
