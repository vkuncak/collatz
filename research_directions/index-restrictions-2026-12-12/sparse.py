"""Nested ternary tests. All certification uses integers and the standard library."""
from argparse import ArgumentParser
from math import comb

M = 729
SIX = (6, 9, 15, 18, 24, 26)
TARGET = {27*r+20 for r in SIX}
ODD, TIME = 317, 200


def check_small():
    """Strong induction. Every n=2,...,16384 reaches a smaller integer."""
    assert (3*16384+1)**TIME < 2**ODD * 16384**TIME
    longest = 0
    for start in range(2, 16385):
        x = start
        for j in range(1, 1001):
            x = (3*x+1)//2 if x % 2 else x//2
            if x < start:
                longest = max(longest, j)
                break
        else:
            raise RuntimeError(start)
    return longest


def potential():
    """Largest score since the last target without traversing the odd loop."""
    p = {r: 0 for r in TARGET}
    for _ in range(M):
        old = p.copy()
        for u, val in old.items():
            if u in (728, 364):
                continue
            for b in (0, 1):
                v = 365*((1+2*b)*u+b) % M
                w = val + ODD*b - TIME
                if v not in TARGET and (v not in p or w > p[v]):
                    p[v] = w
        if p == old:
            break
    # Verify the inequalities separately from their construction.
    assert set(p) == {i for i in range(M) if i%3 and i != 364}
    assert all(p[r] == 0 for r in TARGET)
    for u, val in p.items():
        if u == 728:
            continue
        for b in (0, 1):
            v = 365*((1+2*b)*u+b) % M
            if v not in TARGET:
                assert p[v] >= val + ODD*b - TIME
    # These two allowances follow from the forced forward exit.
    p[728], p[364] = 2*TIME, TIME
    assert max(p.values()) == 502
    return p


P = potential()


def survives(k, d):
    """Membership of k mod 3**d. The search stops at d-3 odd inversions."""
    if d < 3 or k < 0:
        raise ValueError("Require d >= 3 and k >= 0")
    x = 27*(k % 3**d)+20
    if x % M not in TARGET:
        return False
    # When t steps with o odd inversions have been taken, debt = 200*t - 317*o.
    stack = [(x, d-3, 0)]
    while stack:
        v, remaining, debt = stack.pop()
        if v % 3 == 0 or debt > P[v % M]:
            continue
        if remaining == 0:
            return True
        stack.append((2*v, remaining, debt+TIME))
        if v % 3 == 2:
            stack.append(((2*v-1)//3, remaining-1, debt+TIME-ODD))
    return False


def depth(k):
    """max(3, floor(log_3(k))) with depth(0) = 3."""
    if k < 0:
        raise ValueError("negative index")
    power, d = 81, 3
    while power <= k:
        power *= 3
        d += 1
    return d


def sparse(k):
    return survives(k, depth(k))


def levels(last):
    """Generate all residues by lifting only the survivors of the previous test."""
    rows = list(SIX)
    yield 3, rows
    for d in range(4, last+1):
        rows = [k+t for t in range(0, 3**d, 3**(d-1)) for k in rows
                if survives(k+t, d)]
        yield d, rows


def check():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("16384 small starts checked, maximum steps to descent", check_small())
    print("Potential range", min(P.values()), max(P.values()))
    # (alpha^alpha/(alpha-1)^(alpha-1))^200 < (3^.95)^200.
    assert 317**317 < 3**190 * 117**117 * 200**200
    # Test direct evaluation and lifting, including ternary carries.
    for d, rows in levels(8):
        assert rows == [k for k in range(3**d) if survives(k, d)]
        assert rows == [k for k in range(3**d) if survives(k+4*3**d, d)]
        assert len(rows) <= 729 * comb((ODD*(d-3)+502)//TIME, d-3)
    print("Exact lifts through depth 8 and the strict exponent bound verified")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--depth", type=int, default=10)
    p.add_argument("--show", action="store_true")
    p.add_argument("--index", type=int)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        check()
    if args.index is not None:
        print("index, depth, survives", args.index, depth(args.index), sparse(args.index))
    else:
        for d, row in levels(args.depth):
            print(f"d={d:2}, modulus={3**d:>9}, count={len(row):>7}, fraction={len(row)/3**d:.7f}")
            if args.show:
                print(row)
