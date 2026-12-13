"""Exact arithmetic for PERIOD.md. Use --run to repeat the binary tree check."""
import argparse
import contextlib
import csv
import io
import runpy
import subprocess
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "landing-dynamics-2026-12-12" / "check_cycles.py"
# Reuse the 36-edge reciprocal certificate and the five small Farey pairs.
with contextlib.redirect_stdout(io.StringIO()):
    old = runpy.run_path(str(OLD))

J = 95
M = 2**71
k = Q(317, 200)
a = k-1
delta = 2/k-1
D = Q(47, 10)
H = [72250, 76250, 81000, 87435, 97635, 113802, 139427,
     180042, 244417, 346451, 508175, 764508, 1170796]
K = len(H)-1
S = 8  # maximum number of visits between cuts made by the finite check
cut_offsets = [0, 4, 8, 15]
assert (M+2)**1000 < 2*(M+1)**1000  # shifted even ratio < 2^(-999/1000)
assert 3**200 < 2**317
assert 19**200 * 2**101 < 27**200  # log2(19/27) + 3a < 1.25
# The heights here differ at 14 from the ones in the reciprocal bound.
height = [1,3,2,1,1,2,1,3,1,1,3,2,1,1,3,1,3,1,1,3,2,1,1,2,1,3,0]
for v in range(27):
    if v % 3 == 0:
        continue
    for bit in (0, 1):
        w = (14*(3**bit*v+bit)) % 27
        assert w % 3
        reward = 2*(w == 20) + (v == w == 26)
        assert 2*bit-1+height[w]-height[v] <= reward
        assert (585 if bit else -999)+585*(height[w]-height[v]) <= 585*reward
for i, shift in enumerate(cut_offsets):
    assert H[i] >= 72250 + shift*1000
for _ in range(S):
    H.append((317*H[-1]+199)//200 + 1170)
for i in range(K, K+S+1):
    assert Q(H[i]+2000, 1000) < D*k**i
# A piece with at most 20 visits, or the initial part before the last restart.
assert (Q(H[3], 1000)+2)*(k**(K+S+1)-1)/a < 10**7
assert J*10**7 < 10**12


def logs(n):
    """Rigorous enclosure of ln(n), n in {2,3}, by the atanh series."""
    x = Q(n-1, n+1)
    s = 2*sum(x**j/j for j in range(1, 801, 2))
    return s, s+2*x**801/(801*(1-x*x))


l2, u2 = logs(2)
l3, u3 = logs(3)
assert 2*l2 > 1


def farey(p, q, r, s, target):
    assert min(p, q, r, s) > 0 and p*s-r*q == 1
    assert r*u2 < s*l3 and M*(p*l2-q*u3) > target
    return p+r


middle = farey(
    15595362617850281768593909429045234460775155620283257999238706514619039084940821646942363552051719595,
    9839578293337797619473852341063986622817432725612139142635312332059373582083704902553326573791943959,
    7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766,
    4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601,
    Q(1, 2**270))
large = farey(49373105075258054570781, 31150961018190238869556,
              111008006580367017292166, 70038254236209687807437, Q(9, 10000))
assert 2*10**100 < middle and 2**77 < large
# The very large range. Either log input from PERIOD.md suffices.
assert Q(7, 2)*J+1 < 2**10
assert (2*J + k**J/a)/delta < 2**68
assert 14*334*2**79 < 2*10**100 < 2**334
assert 14*2**79 < 2*10**100*l2
assert 2**68*(12+Q(2*10**100, 2**79)) < 2*10**100
# The middle pair and the large pair then bring P into the original table.
assert Q(7, 2)*J*2**270*M+1 < 2**350
assert 2**68*352 < 2**77
assert Q(7, 2)*J*10000*M/9+1 < 2**91
pairs = old["pairs"]
cuts = [farey(*row) for row in pairs]
assert (2*J + 93*k**J/a)/delta < cuts[0]
assert Q(7, 2)*J < pairs[-1][-1]
print("Growth, tail, 36 edges, bootstrap and seven Farey pairs verified")

for row, skip in enumerate([0, 2, 5, 9]):
    # With skip+l+1 cuts at level l, 0 <= l <= 3, the largest exponent
    # after summing is J-skip. Therefore no such collection of cuts exists.
    upper = (2*J + 10**12 + D/a*(k**(J-skip)+J*k**4))/delta
    assert upper < cuts[row+1]
    correction = Q(7, 2)*(skip + Q(1, 19)*(1+Q(1, 16)+Q(1, 256)+Q(J, 2**15)))
    assert correction < pairs[row][-1]
    print(f"Row {row+1}: P < {int(upper)+1} with enough cuts, "
          f"otherwise M*Lambda < {correction}")


def check_log(text):
    rows = list(csv.reader(io.StringIO(text), delimiter=" "))
    assert rows[0] == "i budget next min_r max_r nodes max_visits max_depth".split()
    assert len(rows) == K+1
    for i, line in enumerate(rows[1:]):
        j, start, end, lo, hi, size, visits, depth = map(int, line)
        assert (j, start, end) == (i, H[i], H[i+1])
        assert 1170 <= end-start
        assert (lo, hi) == ((end-start-1170)//585+1, start//1000)
        assert 0 < size and 1 <= visits <= S and 0 < depth <= 128


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, help="compiled check_windows or check_inverse executable")
    args = parser.parse_args()
    if args.run:
        output = subprocess.check_output([args.run.resolve()], text=True)
        check_log(output)
        assert output == (HERE/"windows.txt").read_text()
        print("Rechecked every binary window and matched the receipt")
    else:
        print("Arithmetic only. Use --run to repeat the separate C++ calculation.")
