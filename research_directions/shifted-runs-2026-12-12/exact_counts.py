"""Small independent checks for COUNTS.md. Python 3. No dependencies."""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd, lcm


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def order(q):
    h = 1
    while pow(2, h, q) != 1 % q:
        h += 1
    return h


def constants(q, D, r):
    f = order(q)
    s = 1
    while f % 3 == 0:
        s += 1
        f //= 3
    P = 2 * 3**(D+r-1)
    return P, lcm(P, order(q)), s


def log2_unit(u, d):
    """Solve 2^w = u mod 3^d, d positive, u a unit."""
    w = 0 if u % 3 == 1 else 1
    period = 2
    for _ in range(1, d):
        mod = (period//2)*9
        w = next(a for a in (w, w+period, w+2*period)
                 if pow(2, a, mod) == u % mod)
        period *= 3
    return w


def inverse_count(y, t, r, q, D):
    """Exhaust actual positive predecessors, forbidding any other state <= y."""
    row = {(y, 0)}
    for _ in range(t):
        nxt = set()
        for z, j in row:
            nxt.add((2*z, j))
            if j < r and z % 3 == 2 and (2*z-1)//3 > y:
                nxt.add(((2*z-1)//3, j+1))
        row = nxt
    return Counter(x % (q*3**D) for x, j in row if j == r)


def word_count(y, t, r, q, D):
    """Evaluate affine words independently, then test strict passage."""
    counts = Counter()
    for pos in combinations(range(t), r):
        c = sum(3**(r-1-i)*2**p for i, p in enumerate(pos))
        x, rem = divmod(2**t*y-c, 3**r)
        if rem:
            continue
        v = x
        for _ in range(t):
            if v <= y:
                break
            v = step(v)
        else:
            assert v == y
            counts[x % (q*3**D)] += 1
    return counts


def leading(y, t, r, q, D):
    """Count admissible phase vectors over a full period, without ordering."""
    P, H, s = constants(q, D, r)
    counts = Counter()
    mod = q*3**(D+r)
    for positions in product(range(H), repeat=r):
        c = sum(3**(r-1-i)*pow(2, p, mod) for i, p in enumerate(positions))
        z = (pow(2, t, mod)*y-c) % mod
        if z % 3**r == 0:
            counts[z//3**r] += 1
    for a in range(3**D):
        assert sum(counts[j] for j in range(a, 3**D*q, 3**D)) == H**r//P
    if r >= q-1+s:
        assert len(counts) == q*3**D
    return counts


def residue_witness(y, t, r, q, D, z):
    """Construct one vector of residues from the proof, using q-1 switches.
    Positions are residues only. Their increasing representatives must fit."""
    P, H, s = constants(q, D, r)
    assert r >= q-1+s
    f = order(q)
    last_mod = gcd(P, f)
    target = pow(2, t, q*3**(D+r))*y - 3**r*z
    lower = [3**i for i in range(1, r)]
    u = target-sum(lower)
    p0 = log2_unit(u, D+r) % last_mod
    need = (u-pow(2, p0, q)) % q
    selections = {0: ()}
    for j in range(s, s+q-1):
        selections.update({(v+pow(3, j, q)) % q: a+(j,)
                           for v, a in selections.items()})
    ones = selections[need]
    w = log2_unit(u-sum(3**j for j in ones), D+r)
    w = next(a for a in range(w, H, P) if a % f == p0)
    phases = [int(j in ones) for j in range(r-1, 0, -1)] + [w]
    positions = []
    for a in phases:
        low = positions[-1]+1 if positions else 0
        positions.append(low+(a-low) % H)
    c = sum(3**(r-1-i)*pow(2, p, q*3**(D+r)) for i, p in enumerate(positions))
    assert (target-c) % (q*3**(D+r)) == 0
    return positions


def main():
    cases = 0
    for q, D, r in [(1, 2, 1), (5, 1, 2), (7, 0, 3), (13, 1, 3)]:
        for y in (1, 2, 5):
            for t in (9, 13, 18):
                a = inverse_count(y, t, r, q, D)
                assert a == word_count(y, t, r, q, D)
                cases += 1
    print(cases, 'word vs strict inverse counts agree')
    # Along a time progression of stride H the r-th forward difference
    # of t^r/(r! H^r) is 1. Compare actual counts with the phase formula.
    for q, D, r in [(1, 2, 1), (5, 0, 2), (7, 0, 2), (1, 0, 3)]:
        _, H, _ = constants(q, D, r)
        y, t = 5, 2*H+3
        rows = [inverse_count(y, t+i*H, r, q, D) for i in range(r+1)]
        top = leading(y, t, r, q, D)
        for j in range(3**D*q):
            assert top[j] == sum((-1)**(r-i)*comb(r, i)*row[j]
                                 for i, row in enumerate(rows))
        print((q, D, r), 'phase counts match leading differences', sorted(top.items()))
    n = 0
    for q in (1, 5, 7, 11, 13):
        for D in (0, 1):
            r = q-1+constants(q, D, 1)[2]
            for z in range(q*3**D):
                for t in (10, 101):
                    residue_witness(5, t, r, q, D, z)
                    n += 1
    print(n, 'constructed phases pass both congruences')


if __name__ == '__main__':
    main()
