"""Compare every stop-time count and its first witness with direct simulation."""
from collections import Counter
from pathlib import Path
import subprocess
import sys


def direct(width, goal):
    limit = 2 ** (width - 1)
    floor = limit // 4
    counts, least = Counter(), {}
    unknown = 0
    for start in range(floor, limit):
        y = start
        for t in range(1, 161):
            if y % 2:
                y = 3 * y + 1
            if goal != "exact":
                y %= 2 * limit         # Reproduce the actual numerator convention.
            y //= 2
            if (y < start if goal == "drop" else not floor <= y < limit):
                least.setdefault(t, start)
                counts[t] += 1
                break
        else:
            unknown += 1
    return unknown, [(t, counts[t], least[t]) for t in sorted(counts)]


def parse(rows):
    tokens = rows[0].split()
    header = dict(zip(tokens[::2], map(int, tokens[1::2])))
    table = [tuple(map(int, row.split())) for row in rows[1:]]
    assert sum(n for _, n, _ in table) + header["unresolved"] == header["states"]
    assert (header["latest_observed"], header["ties"], header["least"]) == (
        table[-1] if table else (0, 0, 0))
    return header["unresolved"], table


def small(binary):
    runs = 0
    for width in range(3, 20):
        for goal in ("drop", "leave", "exact"):
            p = subprocess.run([binary, str(width), goal], capture_output=True, text=True)
            unknown, expected = direct(width, goal)
            assert p.returncode == int(unknown > 0), (width, goal, p.stderr)
            assert parse(p.stdout.splitlines()) == (unknown, expected), (width, goal)
            runs += 1
    print(f"{runs} complete small histograms agree, including the unresolved cases.")


def large():
    path = Path(__file__).with_name("band64.txt")
    record = {"drop": (87, 2307338723196512327), "leave": (95, 5140273982168969631),
              "exact": (82, 7770996043100124786)}
    seen = set()
    for block in path.read_text().split("# ")[1:]:
        goal, *lines = block.splitlines()
        unknown, rows = parse(lines)
        assert goal not in seen and unknown == 0
        seen.add(goal)
        assert sum(n for _, n, _ in rows) == 3 * 2**61
        assert rows[-1] == (record[goal][0], 1, record[goal][1])
        for t, _, x in rows:
            y = x
            assert 2**61 <= x < 2**63
            for i in range(1, t + 1):
                if y % 2:
                    y = 3 * y + 1
                if goal != "exact":
                    y %= 2**64
                y //= 2
                end = y < x if goal == "drop" else not 2**61 <= y < 2**63
                assert end == (i == t), (goal, t, i, x)
        print(f"{goal} at width 64, checked {len(rows)} witnesses and the total.")
    assert seen == record.keys()

    x = 231353415273427061509801283936516643666511344031
    assert 0 < x < 2**158
    for t in range(96):
        assert (1 <= (x >> 61) % 8 <= 3) == (t < 95)
        x = (3*x+1 if x % 2 else x) // 2
    print("The exact 158-bit representative gives precisely 95 good readings.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. This script uses assertions.")
    small(sys.argv[1])
    large()
