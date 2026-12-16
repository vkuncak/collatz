"""Test robust winning words, low residues and both clocks against integer orbits.

Use exactly T on nonnegative integers. An exhaustive check of the history
is practical only on the small bands. Larger data use winning_layers.
"""
from collections import Counter
import importlib.util
from pathlib import Path

source = (Path(__file__).resolve().parents[2] /
          "isolated-peaks-2026-12-14" / "word_selection.py")
spec = importlib.util.spec_from_file_location("winner", source)
winner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(winner)


def direct(k, extra):
    """Full search of the preceding rows, no multiplier comparison."""
    limit = k+extra
    time, rises = {}, {}
    safe = [set() for _ in range(extra+1)]
    # Ascending starts. At a height store minimal time and minimal odd count
    # separately. Either clock suffices. Include earlier steps of this row,
    # so a repeat also disqualifies the candidate.
    for x in range(1, 2 << k):
        y = x
        d = h = 0
        ok = True
        while d <= limit or h <= limit:
            if time.get(y, d+1) <= d or rises.get(y, h+1) <= h:
                ok = False
            if ok and d >= k and d <= limit and x >= 1 << k:
                safe[d-k].add(x)
            time[y] = min(time.get(y, d), d)
            rises[y] = min(rises.get(y, h), h)
            h += y & 1
            d += 1
            y = winner.step(y)
    return safe


def table():
    print("low extra robust wins_in_band both_clocks")
    tests = {n: direct(n, 6) for n in (6, 8, 10, 12, 14)}
    for t, layer in winner.winning_layers(depth=26, cross_check=12):
        for n in (*tests, 16, 20, 24):
            m = t-n
            if not 0 <= m <= 6:
                continue
            size = 1 << n
            freq = Counter(r % size for r in layer.values())
            # Each length-t word corresponds to one binary representative.
            # Its first n parities give exactly its low n-bit residue.
            common = {r for r, c in freq.items() if c == 1 << m}
            realized = {x for x in layer.values() if size <= x < 2*size} if m else {
                size+r for r in layer.values()
            }
            assert {size+r for r in common} <= realized
            for r in common:
                x = size+r
                y = x
                for _ in range(n):
                    y = winner.step(y)
                assert y >= (x << m)
            exact = "-"
            if n in tests:
                actual = tests[n][m]
                assert actual == realized, (n, m, actual ^ realized)
                exact = len(actual)
            print(n, m, len(common), len(realized), exact, flush=True)


if __name__ == "__main__":
    table()
