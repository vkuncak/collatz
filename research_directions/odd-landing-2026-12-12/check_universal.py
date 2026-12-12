"""Residue checks and direct replays for UNIVERSAL.md."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def landing(x):
    n = T(x)
    while n != 1 and n % 27 != 20:
        n = T(n)
    return n


def canonical_index(z):
    """For a landing value z in the image of the 83 mod 128 class."""
    assert z >= 20 and z % 27 == 20
    h, w = 0, 4*z+1
    while w % 3 == 0:
        h, w = h+1, w//3
    assert h >= 3
    lam = h-3
    if (w << lam) % 3 != 2:
        if lam == 0:
            return None
        lam -= 1
    q = w << lam
    m, rem = divmod(q, 3)
    assert rem == 2 and 27*(128*m+83)+20 == 1152*q-43
    return 128*m+83


def residue_checks():
    heights = {2: (1, 7, 10, 16, 19, 25), 1: (2, 5, 11, 14, 20, 23),
               0: (4, 8, 13, 17, 22), -1: (26,)}
    f = {u: h for h, nodes in heights.items() for u in nodes}
    edges = {(u, p): (14*(3**p*u+p)) % 27 for u in f for p in (0, 1)}
    for (u, p), v in edges.items():
        if u != 26 and v != 20:
            assert 2*p-1 <= f[u]-f[v]
    for target, expected in [(20, {(4, 1), (13, 0), (13, 1), (22, 1)}),
                             (13, {(26, 0)}), (4, {(8, 0)}), (22, {(17, 0)})]:
        assert {key for key, v in edges.items() if v == target} == expected
    assert edges[26, 1] == 26 and edges[20, 0] == 10
    n = 20
    for p, v in zip((1, 0, 0, 0, 0, 0, 0), [17, 22, 11, 19, 23, 25, 26]):
        n = edges[n, p]
        assert n == v
    assert Q(9, 8)*Q(5, 6)*21-Q(1, 4) < 20
    assert Q(256, 3)*Q(9, 4) == 192 and Q(256, 3)*Q(27, 16) == 144
    assert 192*20+149 == 27*147+20 and 144*20+245 == 27*115+20
    assert (10+1)*pow(8, -1, 3) % 3 == 1
    assert (20+1)//3*pow(2, -1, 3) % 3 == 2
    print("Height inequalities, final predecessors, prefix and constants checked.")


def replay(count):
    rises = even = tight = 0
    for k in range(count):
        x = 27*k+20
        z = landing(x)
        if z < x:
            continue
        rises += 1
        j = canonical_index(z)
        assert j is not None and j % 128 == 83 and j <= 192*k+147
        y = 27*j+20
        assert landing(y) == z
        if k % 2 == 0:
            even += 1
            assert j <= 144*k+115
            n = x//2+1
            r = (n & -n).bit_length()-1
            full = r >= 3 and (3**r*(n >> r)) % 4 == 3
            assert (j == 144*k+115) == full
            tight += full
    print(count, "inputs,", rises, "nondecreasing,", even,
          "even nondecreasing,", tight, "equalities for this even construction.")


if __name__ == "__main__":
    residue_checks()
    replay(100000)
