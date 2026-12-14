"""Replay the terminal table with the fall clock and no suffix table."""
from pathlib import Path

from peaks import tick


def row(x):
    n = t = 0
    while x != 1:
        cost, x = tick(x)
        n += 1
        t += cost
        assert t < 10000
    return t, n, t-2*n


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows = Path(__file__).with_name("terminal.txt").read_text().splitlines()
    assert len(rows) == 29
    for k, line in enumerate(rows[1:], 1):
        b, t, e, a, defect, xt, xe, xa = map(int, line.split())
        assert b == k and defect == 2*e+a-t == 0
        starts = range(2**(k-1), 2**k)
        assert all(x in starts for x in (xt, xe, xa))
        assert row(xt) == (t, e, a) and row(xe)[1] == e and row(xa)[2] == a
        if k <= 16:
            data = [row(x) for x in starts]
            for j, (score, first) in enumerate(zip((t, e, a), (xt, xe, xa))):
                column = [r[j] for r in data]
                assert max(column) == score and starts[column.index(score)] == first
    window = [row(x) for x in range(325, 650)]
    assert tuple(map(max, zip(*window))) == (92, 40, 13)
    assert row(649) == (92, 40, 12) and row(327) == (91, 39, 13)
    print("All witnesses through 28 bits, all starts through 16 bits and the shifted interval agree.")


if __name__ == "__main__":
    check()
