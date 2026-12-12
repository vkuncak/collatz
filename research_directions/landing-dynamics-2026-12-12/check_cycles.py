"""Exact rational checks for CYCLES.md. Run with Python 3, without -O."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

M = 2**71
# f, 10 D, 10 C
weights = {
    **dict.fromkeys([1, 7, 19, 25, 10, 16], (2, 31, 31)),
    **dict.fromkeys([2, 11, 14, 23, 5, 20], (1, 62, 41)),
    **dict.fromkeys([8, 17], (0, 110, 51)),
    **dict.fromkeys([4, 22], (0, 55, 51)),
    13: (0, 95, 61),
    26: (-1, 190, 61),
}
assert set(weights) == {r for r in range(27) if r % 3}
assert (3 * M + 1)**200 < 2**317 * M**200
assert (3 * M + 1) * 1000 < 2 * M * 1501
for u, (f, d, c) in weights.items():
    for b in (0, 1):
        v = 14 * ((1 + 2 * b) * u + b) % 27
        g, e, a = weights[v]
        assert 2*b - 1 <= f - g + 2*(v == 20) + (u == v == 26)
        if v != 20 and not (u == v == 26):
            t = (d + 10*b) * (Q(1501, 1000) if b else Q(1, 2))
            assert t <= e and min(c + 10*b, t) <= a
print("36 unit edges and the reciprocal weights verified")


def logs(n):
    """Enclose ln(n) by the atanh series and a geometric tail."""
    x = Q(n-1, n+1)
    s = 2 * sum(x**j / j for j in range(1, 201, 2))
    return s, s + 2 * x**201 / (201 * (1-x*x))


l2, u2 = logs(2)
l3, u3 = logs(3)
assert u2 * 1584 < l3 * 1000
# Above and below log_2 3. Last column is a lower bound on M * Lambda.
pairs = [
    (325919355854421968365, 205632218873398596256,
     12261796429850908150604, 7736332199829210068325, Q(21, 100)),
    (123139092617126647266, 77692117359936589403,
     202780263237295321099, 127940101513462006853, 8),
    (43497921996957973433, 27444133206411171953,
     79641170620168673833, 50247984153525417450, 23),
    (7354673373747273033, 4640282259296926456,
     36143248623210700400, 22803850947114245497, 63),
    (630118245525664765, 397560349370386783,
     6724555128221608268, 4242721909926539673, 358),
]
for p, q, r, s, bound in pairs:
    assert p*s - r*q == 1
    assert M*(p*l2 - q*u3) > bound
    assert r*u2 - s*l3 < 0
    print(f"P < {p+r} implies M * Lambda > {bound}")


def period(h, B):
    k = Q(1585, 1000)
    a = Q(584, 1000)
    return (178 + ((B-4)/a + 3 + 2/a) * (k**(90-h) + 89)) / (2/k-1)


k = Q(1585, 1000)
assert (178 + 1024/Q(584, 1000) * (k**89 + 89)) / (2/k-1) < 2**72
assert 2**72 < pairs[0][0] + pairs[0][2]
assert 10 + Q(133, 10)*72 < 1024
assert Q(133, 10) < 1024*l2
# h range, number of cuts, B, relative reciprocal bound, pair index
tail = Q(89, 4096)
cases = [
    (0, 0, 1, 1024, 0, 0),
    (1, 1, 1, 83, Q(1, 64), 0),
    (1, 1, 1, 77, 1, 1),
    (2, 2, 2, 83, 2, 1),
    (3, 3, 3, 83, 2 + Q(1, 8), 1),
    (3, 3, 3, 74, 3, 2),
    (4, 6, 4, 83, 6, 2),
    (7, 17, 7, 83, 17, 3),
    (18, 89, 18, 83, 89, 4),
]
for lo, hi, cuts, B, low, i in cases:
    p, q, r, s, bound = pairs[i]
    assert period(cuts, B) < p+r
    assert Q(7, 2) * (low + tail) < bound
    print(f"h = {lo}..{hi}, B = {B}, pair {i+1} verified")
