"""Check the residue facts and replay examples for ODD.md."""
from collections import Counter

P = {r: h for h, residues in [
    (27, (1, 7, 10, 16, 19, 25)),
    (18, (2, 5, 11, 14, 20, 23)),
    (12, (4, 8, 13, 17, 22)),
    (8, (26,)),
] for r in residues}


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def inverse(n, word):
    result = [n]
    for op in word:
        assert n > 1 and n % 27 != 20
        if op == 'O':
            assert n % 3 == 2
            n = (2*n-1)//3
        else:
            assert op == 'E'
            n *= 2
        result.append(n)
    assert n % 54 == 47
    return result


def residues():
    assert set(P) == {r for r in range(27) if r % 3}
    incoming = {r: set() for r in P}
    for r in P:
        for bit in (0, 1):
            t = 14*(3**bit*r+bit) % 27
            incoming[t].add((r, bit))
            if r != 26 and t != 20:
                num, den = (3, 2) if bit else (2, 3)
                assert num*P[t] <= den*P[r]
    assert incoming[13] == {(26, 0)}
    assert incoming[20] == {(4, 1), (13, 1), (13, 0), (22, 1)}
    assert incoming[4] == {(8, 0)} and incoming[22] == {(17, 0)}
    assert incoming[26] == {(25, 0), (8, 1), (17, 1), (26, 1)}
    assert [(3*r+1)*41 % 81 for r in (8, 17)] == [53, 26]
    for m, stride, word, final in [
        (53, 81, 'EEEEEEO', [20]),
        (242, 243, 'EEEEEEOEEO', [11, 22, 17, 20]),
    ]:
        vals = inverse(m, word)
        assert [v % 27 for v in vals] == [26, 25, 23, 19, 11, 22, 17] + final
        # Every lift stays in the same residue at each inversion.
        for op in word:
            if op == 'O':
                assert stride % 3 == 0
                stride //= 3
            stride *= 2
            assert stride % 27 == 0
    print('Verified 36 transitions and both inverse words.')


def landing(x):
    n = x
    first = None
    for _ in range(10000):
        n = step(n)
        if n == 1 or n % 27 == 20:
            return n, first
        if first is None and n % 27 == 26:
            first = n
    raise AssertionError('Example exceeded replay budget')


def right(v):
    d = v+1
    while d % 2 == 0:
        d = 3*d//2
    return d % 4 == 3


def partner(x):
    z, n = landing(x)
    assert z >= x and n is not None
    if x % 16 == 8:
        u = x//8
        if right(u):
            return 'earlier right', 4*x+21
        if u % 4 == 3:
            p = 3*u-1
            assert p < x and p % 4 == 0 and landing(p)[0] == z
            return 'induction', partner(p)[1]
    if n % 81 == 53:
        return 'direct', inverse(n, 'EEEEEEO')[-1]
    if n % 81 == 80:
        assert n % 2 and 4*n <= x
        return 'even entry', inverse(step(n), 'EEEEEEOEEO')[-1]
    assert n % 81 == 26
    if right(n):
        return 'right', inverse(2*n+1, 'EEEEEEO')[-1]
    assert n % 2
    return 'left', inverse((n-1)//2, 'EEEEEEO')[-1]


def examples():
    examples = Counter()
    for k in range(0, 1000000, 2):
        x = 27*k+20
        z, n = landing(x)
        if z < x:
            continue
        case, y = partner(x)
        assert y % 54 == 47 and landing(y)[0] == z
        assert y <= (24*x+53 if x % 4 == 0 else 144*x+245)
        examples[case] += 1
    # Examples of the rarer entry by halving outside this sample.
    for k in (3145724, 141674262):
        x = 27*k+20
        case, y = partner(x)
        assert case == 'even entry'
        assert y % 54 == 47 and landing(x)[0] == landing(y)[0]
        assert y <= (24*x+53 if x % 4 == 0 else 144*x+245)
    print('Nondecreasing examples among first 500,000 even indices', dict(examples))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    residues()
    examples()
