"""Enumerate and minimize the paired-word DFA for both Collatz powers."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from finite import build, quotient


def shortcut(x):
    return (3*x+1 if x % 2 else x) // 2


def run(k, x, slow):
    for _ in range(k):
        x = 3*x+1 if slow and x % 2 else shortcut(x)
    return x


def start(k):
    return (k, 0, 0, 0) if k else (0, 0)


def step(k, state, pair, slow):
    if state is None:
        return None
    b, a = pair
    if len(state) == 4:
        r, h, c, y = state
        z = c + b * 3**h
        d = k - r - slow*h
        r -= 1 + slow*(z % 2)
        h += z % 2
        c = shortcut(z)
        y += a << d
        if r < 0:  # clock stops immediately before the halving
            return None if y % 2 else (h, c-y//2)
        return (r, h, c, y) if r else (h, c-y)
    h, delta = state
    z = delta + b * 3**h - (a << (k-slow*h))
    return None if z % 2 else (h, z // 2)


def accept(state, slow):
    if state is None:
        return False
    if len(state) == 4:
        r, h, c, y = state
        return run(r, c, slow) == y
    return state[1] == 0


def counts(k, slow):
    # Independent height merge by one-bit extension.
    values = {(0, 0)}
    early = 0
    for d in range(k):
        live = sum(d + slow*h < k for h, c in values)
        early += live << max(0, d-slow)
        values = {(h + z%2, shortcut(z)) for h, c in values
                  for z in (c, c + 3**h)}
    late = sum((1 << (k-slow*h)) + 3**h - 1
               for h in range(((k+1)//2 if slow else k)+1))
    return early, late


def test(k, slow):
    symbols = [(b, a) for b in range(2) for a in range(2)]
    graph = build(start(k), symbols, lambda q, s: step(k, q, s, slow))
    early, late = counts(k, slow)
    minimal = quotient(graph, lambda q: accept(q, slow))
    assert len(graph) >= minimal == 1 + early + late, (k, len(graph), minimal, early, late)
    for width in range(8):
        for x in range(1 << width):
            correct = run(k, x, slow)
            for y in range(1 << width):
                q = start(k)
                for i in range(width):
                    q = graph[q][((x >> i) & 1)*2 + ((y >> i) & 1)]
                assert accept(q, slow) == (y == correct)
    print(k, early, late, len(graph), minimal)


if __name__ == '__main__':
    for slow in (False, True):
        print('ordinary' if slow else 'shortcut', 'k early late raw minimum-including-sink')
        for k in range(14 if slow else 10):
            test(k, slow)
