"""Exact upper certificate for Theorem 3. Run with Python 3.10+ and C++17."""
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from check_centers import shallow

if not __debug__:
    raise RuntimeError("Do not disable proof checks with -O")

POWER = 3**15
WEIGHT = (0, 204719104, 818876416, 0, 53493568, 201576256, 0, 12794944,
          213974272, 0, 806305024, 251919616, 0, 2580372889, 51179776,
          0, 50394064, 3225210832, 0, 62979904, 3225220096, 0, 806302708,
          15744976, 0, 3936244, 10321491556)


def verify_weights():
    for i, val in enumerate(WEIGHT):
        children = [j for j in range(27) if (3*j+1-2*i) % 27 == 0]
        assert val >= 0 and (val > 0) == (i % 3 != 0)
        assert 4*val == WEIGHT[2*i % 27] + 3*sum(WEIGHT[j] for j in children)


def center_possible(s, D, roots):
    """Reverse to any depth-seven root with j=6h+7, m=3D, h>=15."""
    seen = {}
    steps = odds = 0
    p = s
    while p not in seen:
        assert steps < 10000  # abort on an unverified trajectory
        seen[p] = steps, odds
        odd = p % 2
        odds += odd
        steps += 1
        p = (3*p+17)//2 if odd else p//2
    mu, first_odds = seen[p]
    period = steps-mu
    gain = 2*period-3*(odds-first_odds)
    for root, base_k in roots.items():
        if root not in seen:
            continue
        t, k = seen[root]
        gap = 3*D-(2*t-3*(k+base_k-2))
        if t < mu:
            if gap == 0 and t >= 90 and t % 6 == 0:
                return True
        else:
            assert gain >= 0
            if gain == 0:
                # Keep even the extra cases that miss the time congruence.
                if gap == 0:
                    return True
            elif gap >= 0 and gap % gain == 0:
                lifted = t+(gap//gain)*period
                if lifted >= 90 and lifted % 6 == 0:
                    return True
    return False


def counts(r, roots):
    """An upper set of possible w by residue. Use Python signed integers."""
    scale = 2**r
    low, high = -(880*scale//POWER), 25*scale//POWER
    tally = [0]*27
    for w in range(low + (low % 2 == 0), high+1, 2):
        if w % 3 == 0:
            continue
        n, ones = w, 0
        for _ in range(r):
            if n % 2:
                n = (3*n+1)//2
                ones += 1
            else:
                n //= 2
        D = ones-15
        if D < 0:
            continue
        factor = 3**D
        if not 8*factor <= n <= 25*factor:
            continue
        s = 17*n-405*factor
        if s*s <= 268**2 * 8**D and center_possible(s, D, roots):
            tally[w % 27] += 1
    return tally


def large_windows():
    with TemporaryDirectory() as tmp:
        program = Path(tmp) / "windows"
        src = Path(__file__).with_name("count_windows.cpp")
        run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
             str(src), "-o", str(program)], check=True)
        rows = check_output([str(program)], text=True).splitlines()
    data = {}
    for row in rows:
        r, *tally = map(int, row.split())
        assert r not in data and len(tally) == 27 and min(tally) >= 0
        data[r] = tally
    assert sorted(data) == list(range(36, 41))
    return data


def main():
    verify_weights()
    roots = shallow()
    data = large_windows()
    for r in range(14, 36):
        data[r] = counts(r, roots)
    print("Candidate counts for r = 14,...,40:")
    print([sum(data[r]) for r in sorted(data)])
    assert not any(sum(data[r]) for r in range(14, 27))
    # Sum over every later r, grouping odd v by complete sets of 27.
    inv = Q(POWER, 2**41)
    tail = Q(sum(WEIGHT), WEIGHT[20])*(Q(905, 54)*2*inv + Q(4, 3)*inv**2)
    assert tail < Q(16, 10000)
    print("Tail ceiling in millionths:", ceil(10**6*tail))
    for u, target in ((1, Q(9, 1000)), (2, Q(24, 1000))):
        mass = Q(0)
        for r, tally in data.items():
            weighted = sum(c*WEIGHT[(i+9*u*2**r) % 27] for i, c in enumerate(tally))
            mass += Q(weighted*POWER**2, WEIGHT[20]*4**r)
        print("Unit", u, "ceilings in millionths, finite and total:",
              ceil(10**6*mass), ceil(10**6*(mass+tail)))
        assert mass+tail < target
    assert 3**5 < 2**8 and 2**32 > 3**20
    assert Q(8, 3)**8 < 5**5


if __name__ == "__main__":
    main()
