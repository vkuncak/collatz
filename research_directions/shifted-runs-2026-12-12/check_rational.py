"""Finite checks for the graph and orbit identities in RATIONAL.md."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, prod

if not __debug__:
    raise RuntimeError("Enable assertions")


def affine(word):
    t, h, c = 0, 0, 0
    for bit in word:
        if bit == '1':
            c, h = 3*c + 2**t, h+1
        t += 1
    assert 0 <= c <= 3**h * 2**(t-h) - 2**t <= 3**t - 2**t
    return F(2**t, 3**h), F(c, 3**h)


def graph(word, L):
    """Return whole arcs, the path of arc labels, and an order r."""
    n = len(word)
    starts = {}
    q = None
    for j in range(n-L+1):
        factor = word[j:j+L]
        if factor in starts:
            q, i = j, starts[factor]
        starts[factor] = j
    if q is None:
        return
    u = n-L-q
    P = [len({word[j:j+t] for j in range(q)}) for t in range(L+1)]
    assert P[L] == len(starts)-u
    assert all(a <= b for a, b in zip(P, P[1:]))
    floor_A = len(starts)//L
    c = (1 - F(len(starts), L*(floor_A+1)))/2
    orders = [r for r in range(1, L) if r >= c*L and P[r+1]-P[r] <= floor_A]
    if not orders:
        assert (floor_A+1)*(L-ceil(c*L)) <= len(starts)
        return
    r = max(orders)
    delta = P[r+1]-P[r]
    path = [word[j:j+r+1] for j in range(q)]
    edges = set(path)
    assert path[i][:-1] == path[-1][1:]
    path += [path[i+j % (q-i)] for j in range(L)]
    assert all(a[1:] == b[:-1] for a, b in zip(path, path[1:]))
    assert ''.join(edge[0] for edge in path) == word[:q+L]
    indeg = Counter(e[1:] for e in edges)
    outdeg = Counter(e[:-1] for e in edges)
    assert len(outdeg) == P[r]
    assert sum(x == 2 for x in outdeg.values()) == delta
    assert sum(x == 2 for x in indeg.values()) <= delta+1
    marks = {path[0][:-1], path[-1][1:]}
    marks.update(v for v in outdeg if indeg[v] == 2 or outdeg[v] == 2)
    arcs = {}
    labels = []
    start = 0
    for j, e in enumerate(path, 1):
        if e[1:] in marks:
            arc = tuple(path[start:j])
            assert arcs.setdefault(arc[0], arc) == arc
            labels.append(arc[0])
            start = j
    assert start == len(path) and len(arcs) <= 3*delta+3
    if indeg[path[0][:-1]]:
        assert len(arcs) <= 3*delta+2
    else:
        assert labels.count(labels[0]) == 1
        assert outdeg[path[0][:-1]] == 1
    assert Counter(e for arc in arcs.values() for e in arc) == Counter(edges)
    assert sum(map(len, arcs.values())) == len(edges) <= len(starts)-u
    return arcs, labels, r, q+L, (q-i < L), u


def rotations(arcs, r):
    """Treat as short a set of arcs with total bit length at most r/2."""
    short = []
    for e in sorted(arcs, key=lambda x: (len(arcs[x]), x)):
        if 2*(sum(len(arcs[a]) for a in short) + len(arcs[e])) > r:
            break
        short.append(e)
    start = {e: e[:-1] for e in short}
    end = {e: arcs[e][-1][1:] for e in short}
    succ = {}
    for e in short:
        reachable = {end[e]}
        for _ in short:
            reachable.update(end[a] for a in short if start[a] in reachable)
        if start[e] in reachable:
            assert start[e] not in succ
            succ[start[e]] = e
    cycle = {}
    for e in succ.values():
        lap = [e]
        while end[lap[-1]] != start[e]:
            lap.append(succ[end[lap[-1]]])
            assert len(lap) <= len(short)
        cycle[e] = tuple(lap)
    return cycle


def replay(word, L, counts):
    data = graph(word, L)
    if not data:
        return
    arcs, path, r, R, overlap, u = data
    counts['graphs'] += 1
    counts['overlap' if overlap else 'disjoint'] += 1
    counts['truncated'] += (u > 0)
    cycle = rotations(arcs, r)
    words = {e: ''.join(edge[0] for edge in arc) for e, arc in arcs.items()}
    M, D = {}, {}
    for e, w in words.items():
        M[e], D[e] = affine(w)
    mult = {e: prod(M[a] for a in lap) for e, lap in cycle.items()}
    den = {frozenset(lap): abs(mult[e].denominator-mult[e].numerator)
           for e, lap in cycle.items()}
    Q = prod(den.values())
    assert Q % 2
    # Choose a signed rational start with a prescribed odd denominator.
    d = 5
    _, offset = affine(word)
    a = -d*offset.numerator*pow(offset.denominator, -1, 2**len(word)) % 2**len(word)
    step = (1 if word[-1] == '1' else -1)*2**len(word)
    a += step
    while gcd(a, d) != 1:
        a += step
    z = a
    pref = [F(1)]
    for bit in word[:R]:
        assert z % 2 == int(bit)
        z = (3*z+d)//2 if int(bit) else z//2
        pref.append(pref[-1]*F(2, 3**int(bit)))
    Y = {e: Q*d*D[e]/(1-mult.get(e, 0)) for e in arcs}
    for e in cycle:
        assert (Q/(1-mult[e])).denominator == 1
    j = k = 0
    total = Q*a
    while k < len(path):
        e = path[k]
        lap = cycle.get(e, ())
        first = k
        while lap and tuple(path[k:k+len(lap)]) == lap:
            k += len(lap)
        if k > first:
            counts['powers'] += (k-first > len(lap))
            counts['multiarc'] += (len(lap) > 1)
            running = F(1)
            term = 0
            for f in lap:
                term += running * Y[f]
                running *= M[f]
            end = j+sum(len(words[f]) for f in path[first:k])
            total += (pref[j]-pref[end])*term
            j = end
        else:
            counts['partial'] += (e in cycle)
            total += pref[j]*(1-mult.get(e, 0))*Y[e]
            j += len(words[e])
            k += 1
    assert j == R and total == Q*pref[R]*z
    assert total.numerator % 2**R == 0


if __name__ == '__main__':
    counts = Counter()
    for bits in product('01', repeat=9):
        for L in range(2, 8):
            replay(''.join(bits), L, counts)
    for lap in ('0', '1', '01', '011', '10111', '001011'):
        for w in (lap*40, '1110'+lap*40+'01100', lap*40+'110'+'1'*70+'0'*50):
            replay(w, 20, counts)
    for key in ('overlap', 'disjoint', 'truncated', 'powers', 'multiarc', 'partial'):
        assert counts[key] > 0, (key, counts)
    print(dict(counts))
