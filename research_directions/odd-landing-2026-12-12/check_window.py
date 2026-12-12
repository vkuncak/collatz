"""Count extra retained indices above a finite cutoff. Run from this directory."""
from pathlib import Path
import sys
from contextlib import redirect_stdout
from io import StringIO
from check_universal import landing, canonical_index, T
from check_tighter import cells, minimum

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'three-halvings-2026-12-12'))
from check_density import MOD, SCALE, costs

if not __debug__:
    raise RuntimeError("Enable assertions")


def verify(N=10**6):
    with redirect_stdout(StringIO()):
        rows = list(cells(minimum.one_jump()))
    sets = {128*m+83 for period, first in rows
            for m in range(first, (N+44)//128, period)}
    assert all(j < N for j in sets)
    cost = costs()
    extras = {}
    for k in range(1, N):
        if k in sets:
            continue
        x = 27*k+20
        z = landing(x)
        if z < x:
            continue
        j = canonical_index(z)
        assert j % 128 == 83 and j <= 192*k+147 and landing(27*j+20) == z
        if j < N:
            assert j in sets
            continue
        if x < 1204:
            v = x
            for _ in range(1000):
                if v == 1:
                    break
                v = T(v)
            assert v == 1
            continue
        v = x
        for t in range(1025):
            if cost[v % MOD]*v < SCALE*x:
                break
            v = T(v)
        else:
            raise AssertionError(k)
        extras[j] = max(extras.get(j, 0), t)
    print("First", N, "indices, retained", len(sets))
    steps = (0, 16, 19, 32, 64, 128, 256)
    counts = [sum(n > t for n in extras.values()) for t in steps]
    print("Distinct extras after", steps, counts)
    print("Final elimination at", max(extras.values()))
    if N == 10**6:
        assert len(sets) == 2747
        assert counts == [271398, 119114, 91685, 32062, 4684, 201, 0]
        assert max(extras.values()) == 252


if __name__ == '__main__':
    verify()
