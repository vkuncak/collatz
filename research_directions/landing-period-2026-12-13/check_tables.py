"""Check the common inputs, row summaries and arithmetic. No tree search."""

import argparse
import re
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
PLANS = {
    # Lean source, receipt, cap, roots, nodes, maximum visits, maximum depth, width
    23: ("SmallPlan", "local-windows.txt", 6, 385, 2164894, 6, 58, 30),
    96: ("WindowSchedule", "windows.txt", 8, 858, 282857881702, 6, 120, 72),
    98: ("LongPlan", "windows98.txt", 8, 1239, 1398234645602, 7, 127, 83),
}
FIELDS = "i budget next min_r max_r nodes max_visits max_depth"
RATE = Q(317, 200)


def tables(folder, visits):
    """Compare the C++ input with the full Lean table, including its tail."""
    lean, _, cap, *_ = PLANS[visits]
    header = (folder / "window_tables.hpp").read_text()
    part = header.split(f"if VISITS == {visits}\n", 1)[1].split("#", 1)[0]
    assert f"constexpr int max_skips = {cap};" in part
    raw = part.split("constexpr int budget[] = {", 1)[1].split("}", 1)[0]
    values = [int(e.strip()) for e in raw.split(",")]
    n = len(values) - 1
    source = (folder.parents[1] / "lean" / "Collatz" / f"{lean}.lean").read_text()
    budget = source.split("def budget :", 1)[1].split("| _ => 0", 1)[0]
    rows = re.findall(r"^\s*\| (\d+) => (\d+)$", budget, re.M)
    assert len(rows) == n + cap + (visits != 98)
    if visits != 96:
        assert f"def plan : Plan := ⟨budget,{n},{cap}⟩" in source
    for i, (index, amount) in enumerate(rows):
        if i > n:
            values.append((317*values[-1] + 199)//200 + 1170)
        assert int(index) == i and int(amount) == values[i], (lean, i)
    return n, values


def arithmetic(v, n, budgets, cap):
    if v == 96:
        assert all(b+2000 < 4700*RATE**i for i, b in enumerate(budgets) if i >= n)
        assert Q(47, 10)*RATE**95 <= 499*10**17
        return
    if v == 23:
        a, extra = 1550, 30000
        assert Q(extra, 1000)*RATE**cap < 500
        assert 2**1755*21**1000 <= 27**1000*2**1400
        assert 25000+1400 <= budgets[0]
    else:
        a, extra = 1970, 100000
        assert Q(extra, 1000)*RATE**cap < 10**7
        assert Q(a, 1000)*RATE**97 <= 499*10**17
        assert 2**1755*45**1000 <= 27**1000*2**2500
        assert 2**90 <= 45*2**85
        for i, shift in enumerate((0, 3, 8, 13, 16)):
            assert 71500+1000*shift <= budgets[i]
    for i in range(n+cap):
        assert budgets[i]+2000 <= a*RATE**i + (extra if i < n else 0)


def check(folder, visits, output):
    _, _, cap, *expected = PLANS[visits]
    n, budgets = tables(folder, visits)
    arithmetic(visits, n, budgets, cap)
    lines = output.splitlines()
    assert lines[0] == FIELDS and len(lines) == n+1
    roots = nodes = most = depth = width = 0
    for i, line in enumerate(lines[1:]):
        row, start, end, lo, hi, size, last, length = map(int, line.split())
        assert (row, start, end) == (i, budgets[i], budgets[i+1])
        assert start+1170 <= end
        assert (lo, hi) == ((end-start-1170)//585+1, start//1000)
        assert 1 <= lo <= hi and size > 0 and 1 <= last <= cap
        assert 1 <= length <= 128 and hi+3+128 < 4096
        assert hi-lo+1 >= 4
        roots += hi-lo+1
        nodes += size
        most = max(most, last)
        depth = max(depth, length)
        width = max(width, (start-1000*lo+999)//1000)
    actual = [roots, nodes, most, depth, width]
    assert actual == expected, (visits, actual, expected)
    print(f"{visits} visits: {n} rows, {roots} roots, {nodes:,} nodes, "
          f"maximum visits {most}, depth {depth}, width {width}")


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", nargs=2, metavar=("VISITS", "OUTPUT"),
                        help="also compare a complete fresh run against its receipt")
    args = parser.parse_args()
    for v, (_, receipt, *_) in PLANS.items():
        check(HERE, v, (HERE / receipt).read_text())
    if args.compare:
        v, file = args.compare
        original = HERE / PLANS[int(v)][1]
        assert original.read_bytes() == Path(file).read_bytes(), f"Mismatch at {v}"
        print(f"{file} matches {original.name} byte for byte.")
    print("Checked the input tables and summaries. No trees were recomputed.")


if __name__ == "__main__":
    main()
