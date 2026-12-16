"""Observation-specific equivalence of carry states. No external packages."""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from finite import quotient


def level(a):
    assert a > 0
    j = 0
    while a % 3 == 0:
        a //= 3
        j += 1
    return j


def classify(labels):
    levels = {level(t) for t in range(1, len(labels)) if labels[t] != labels[t-1]}
    groups = [0]
    for t in range(1, len(labels)):
        groups.append(groups[-1] + int(level(t) in levels))
    return tuple(groups)


def graph(q):
    return {c: (c//2, (c+q)//2) for c in range(q)}


def stable(groups, edges):
    seen = {}
    for c, nxt in edges.items():
        targets = tuple(groups[j] for j in nxt)
        if seen.setdefault(groups[c], targets) != targets:
            return False
    return True


def partitions(q, current=(0,)):
    if len(current) == q:
        yield current
    else:
        for j in range(max(current)+2):
            yield from partitions(q, current+(j,))


def refinement(q, a, edges):
    """Forward languages of length at most n, starting with the empty word."""
    colors = [int(c >= a) for c in range(q)]
    first = 2*(q//3**level(a))//3
    t = a
    cuts = set()
    for depth in range(first+1):
        cuts.add(t)
        t = (2*t) % q
        assert len(set(colors)) == 1 + min(first, depth+1)
        assert {j for j in range(1, q) if colors[j] != colors[j-1]} == cuts
        fresh = {}
        result = []
        for i, (l, r) in edges.items():
            key = (colors[i], colors[l], colors[r])
            result.append(fresh.setdefault(key, len(fresh)))
        colors = result


def separation(q, t, a):
    """Shortest word separating t-1 from t for the test carry >= a, low first."""
    if level(t) != level(a):
        return None
    path = []
    while t != a:
        b = t % 2
        path.append(b)
        t = (t+q*b)//2
    return path


def monoids(h):
    """Generate transformations induced by inputs and by prescribed output digits."""
    q = 3**h
    edges = graph(q)
    for reverse in (False, True):
        word = tuple(range(q))
        seen = {word}
        queue = [word]
        for f in queue:
            for b in (0, 1):
                g = tuple(edges[c][(c+b)%2 if reverse else b] for c in f)
                if g not in seen:
                    seen.add(g)
                    queue.append(g)
        ranks = Counter(len(set(f)) for f in seen)
        if reverse:
            assert ranks == {q: (2*q*q//3 if h else 1)}
        elif h:
            assert ranks[1] == q and ranks[2] == (q*q-1)//2
            assert len(seen)-ranks[1]-ranks[2] == q-2


if __name__ == '__main__':
    rng = Random(27)
    for h in range(6):
        q = 3**h
        edges = graph(q)
        if q <= 9:
            keep = [p for p in partitions(q) if stable(p, edges)]
            assert len(keep) == 2**h
            assert all(classify(p) == p for p in keep)
            for p in product(range(2), repeat=q):
                groups = classify(p)
                assert stable(groups, edges)
                assert len(set(groups)) == quotient(edges, p.__getitem__)
        for _ in range(50):
            p = tuple(rng.randrange(3) for c in range(q))
            groups = classify(p)
            assert stable(groups, edges)
            assert len(set(groups)) == quotient(edges, p.__getitem__)
        for a in range(1, q):
            refinement(q, a, edges)
            if h <= 4:
                for t in range(1, q):
                    word = separation(q, t, a)
                    if word is not None:
                        left, right = t-1, t
                        for b in word:
                            assert not left < a <= right
                            left, right = edges[left][b], edges[right][b]
                        assert left < a <= right
        if h <= 4:
            monoids(h)
        print(q, 'carries:', 2**h, 'predicted congruences,',
              max(1, 2*q//3), 'maximum threshold period')
