"""Reproduce the 15-bit calculation and test exact/machine examples in Ch. 63.

Run with Python 3.10+ in this directory. Only uses the standard library.
The independent width checks use the inversion routines from Chapter 61.
"""
from check_width import columns, direct, step


def graph():
    phases = [(11776, 11777), (17664, 17665), (26497, 26498),
              (6978, 6979), (10467, 10469), (15701, 15703),
              (23552, 23555)]
    marks = {u: i for i, (lo, hi) in enumerate(phases) for u in range(lo, hi+1)}
    for lo in (8065, 12098, 18148, 27222, 13796, 20694, 31042):
        marks[lo] = marks[lo+1] = 7
    good = {u for u in range(16, 32768) if not u & 8}
    assert len(good) == 16376 and len(marks) == 32
    assert marks.keys() <= good
    succ = {u: [(u//2, False), ((3*u//2) % 32768, True),
                ((3*u//2+1) % 32768, True)] for u in good}

    def paths(vertices, n):
        live = vertices
        for _ in range(n):
            live = {u for u in vertices if any(v in live for v, _ in succ[u])}
        return live

    far = paths(good, 23)
    assert len(far) == 201
    assert not paths(good-marks.keys(), 29)
    for u, i in marks.items():
        edges = [(v, odd) for v, odd in succ[u] if v in far]
        assert edges
        for v, odd in edges:
            assert odd == (i != 6)
            assert marks[v] == (7 if i == 7 else (i+1) % 7)

    # Alternate check. Repeatedly delete sources and sinks at the same time.
    live = good
    while True:
        inputs = {v for u in live for v, _ in succ[u]}
        outputs = {u for u in live if any(v in live for v, _ in succ[u])}
        new = inputs & outputs
        if live == new:
            break
        live = new
    assert live == marks.keys()
    print(len(good), "initial rows,", len(far), "admit 23 steps,",
          len(live), "survive deletion of sources and sinks")


def cycles(b):
    """Direct small-machine oracle. No tests of parity counts or rotations."""
    limit = 2**b
    seen = bytearray(limit)
    for start in range(limit):
        if seen[start]:
            continue
        path = []
        x = start
        while not seen[x]:
            seen[x] = 1
            path.append(x)
            x = step(x) % limit
        if x in path:
            yield path[path.index(x):]


def small():
    rows = []
    for b in range(18):
        for ring in cycles(b):
            if not any(step(x) >= 2**b for x in ring):
                continue
            u = tuple(x & 1 for x in ring)
            present = set(columns(u, 256))
            assert b in present
            for c in range(b+1):
                assert (c in present) == all(not x >> c & 1 for x in ring)
            for c in range(256):
                assert direct(u, c) == (c in present)
            assert all(a+25 <= c for a, c in zip(sorted(present), sorted(present)[2:]))
            assert 63 not in present
            rows.append((b, len(u), sorted(present)))
    for b, p, bits in rows:
        print("width", b+1, "period", p, "missing positions to 255", bits)
    assert len(rows) == 5


def examples():
    # Fix exact starts independently by the periodic-point congruence.
    for n in range(2, 101):
        t = 7*n
        B = 25*n//2
        mask = 2**(B+1)-1
        modulus = 2**(B+1+t)
        x = y = (-665*pow(601, -1, modulus)) % modulus
        out = y
        for _ in range(t):
            y = step(y)
            out |= y
        assert y > 4**n*x > 0
        assert (~out & mask) == sum(1 << (25*j//2) for j in range(1, n+1))
    print("99 exact examples through bit", B, "and step", t)


if __name__ == "__main__":
    graph()
    small()
    examples()
