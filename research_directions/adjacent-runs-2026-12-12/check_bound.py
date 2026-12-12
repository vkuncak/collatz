"""Integer and rational checks for BOUND.md. Pass the earlier check.py to override its location."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
EARLIER = (Path(sys.argv[1]) if len(sys.argv) > 1 else
           HERE.parent / "sparse-descent-2026-12-12" / "inverse" / "check.py")
spec = spec_from_file_location("earlier", EARLIER)
earlier = module_from_spec(spec)
spec.loader.exec_module(earlier)
T = earlier.T
G, B, A = Q(128, 3), Q(28, 3), 44287


def upper():
    earlier.certify()
    D = 81 * 32
    left = set()
    for r, bits, (a, b, t, word) in earlier.policies():
        if 3*a > 128*D or 3*(a*r+b) > (128*r+28)*D:
            left.add((r, bits))
    assert left == {(1504, 15), (1504, 31)}
    assert 1504 % 27 == 19
    assert (4*19-2) % 27 == (12*19+8) % 27 == 20
    for r in range(4, 16):
        for w in range(1, 55, 2):
            u = (w << r) - 1
            z = 3**r * w - 1
            y = 4*u - 2 if z % 4 == 0 else 12*u + 8
            n, m = u, y
            for _ in range(r+2):
                n = T(n)
            for _ in range(r+4):
                m = T(m)
            assert n == m
    print("Upper bound, exceptional cells", sorted(left))


def lower():
    rows = dict(islice(earlier.centers(), 19))
    targets = {}
    for h in (0, 1):
        for e, row in rows.items():
            for c in row:
                v = 2**(e+h)*(A+1) - c
                targets.setdefault(v, []).append((h, e, c))
                if e >= 6:
                    continue
                for k in range(1, 10):
                    rho = 2**(e+h) * Q(3, 2)**k
                    if rho > G:
                        assert (rho-G)*A > B
                    else:
                        y = rho*(A+1)-c
                        assert y.numerator * pow(y.denominator, -1, 27) % 27 != 20
    assert (min(Q(3, 2)**10, 2**6)-G)*A > B
    assert G*A+B == 1889588
    peak, matches = 0, set()
    for y in range(20, int(G*(A+1))+1, 27):
        n, i, j = y, 0, 0
        while n != 1:
            assert i < 10000
            peak = max(peak, n)
            if n in targets:
                for h, e, c in targets[n]:
                    matches.add((h, e, c, y, i, j))
                    assert y >= G*A+B and Q(2**(h+e+i), 3**j) >= G
            i += 1
            j += n % 2
            n = T(n)
    assert peak == 12324038948 < A*2**19
    assert matches == {(0, e, 3*2**(e-2), 1889588, 7-e, 1)
                       for e in (2, 3, 4)}
    assert Q(3, 2)**11 / 2 > G
    print("Peak", peak, "anchor matches", sorted(matches))


if __name__ == "__main__":
    upper()
    lower()

W = earlier.W
for i, w in enumerate(W):
    assert (w > 0) == (i % 3 != 0)
    assert 4*w == W[2*i % 27] + 3*sum(W[j] for j in range(27)
                                      if (3*j+1-2*i) % 27 == 0)
I = Q(A+1, 2**71)
assert sum(W) == 22906492245 and W[20] == 3225220096
assert 2*G**2*Q(sum(W), W[20])*((A+1)*I/27 + 4*I**2/3) < Q(8, 10**10)
