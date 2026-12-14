"""First arrivals from every start below an edge, on three clocks."""
from peaks import shortcut, tick
from records import count


def landing(x):
    if not x:
        return 0
    for _ in range(5000):
        x = shortcut(x)
        if x == 1 or x % 27 == 20:
            return x
    raise RuntimeError("landing cap")


def fall(x):
    return tick(x)[1]


def explore(k, step, limit=5000):
    """Keep (start, value) for each new state, in increasing start order."""
    edge = 1 << k
    high = set()
    # T is at most doubling, so no smaller row could win the first layer.
    lo = edge//2 if step is shortcut else 0
    rows = ((x, x) for x in range(lo, edge))
    widths = [edge]
    best = (edge-1, 0, 1-edge)
    for t in range(1, limit+1):
        new = []
        for x, y in rows:
            z = step(y)
            if z >= edge and z not in high:
                high.add(z)
                new.append((x, z))
                if z > best[0]:
                    best = (z, -t, -x)
        assert len(new) <= widths[-1]
        widths.append(len(new))
        if not new:
            assert sum(widths) == edge + len(high)
            return widths, high, (best[0], -best[1], -best[2])
        rows = new
    raise RuntimeError("layer cap")


def unpruned(k, step, widths, high, best):
    edge = 1 << k
    seen = set(range(edge))
    column = list(range(edge))
    top = (edge-1, 0, 1-edge)
    for t, w in enumerate(widths[1:], 1):
        column = [step(y) for y in column]
        delta = set(column) - seen
        assert len(delta) == w
        seen.update(delta)
        top = max(top, max((y, -t, -x) for x, y in enumerate(column)))
    assert len(seen) == edge + len(high) and high <= seen
    assert best == (top[0], -top[1], -top[2])


def survivors(k):
    """Actual first k outputs above the entire band, without merging."""
    edge = 1 << k
    n = 0
    for x in range(edge//2, edge):
        y = x
        for _ in range(k):
            y = shortcut(y)
            if y < edge:
                break
        else:
            n += 1
    return n


def check():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    print("k active above fresh_at_k last_nonempty distinct_high maximum time start")
    for k in range(2, 21):
        w, h, top = explore(k, shortcut)
        if k <= 10:
            unpruned(k, shortcut, w, h, top)
        n = survivors(k)
        active = count(k-1, k-1)
        assert w[k] <= n <= active
        if k >= 8:
            assert count(k-7, k-7) <= n
        print(k, active, n, w[k], len(w)-2, len(h), *top)
    print("k clock last_nonempty distinct_high maximum time start")
    for k in (5, 8, 12, 16):
        edge = 1 << k
        wt, ht, bt = explore(k, shortcut)
        wf, hf, bf = explore(k, fall)
        wl, hl, bl = explore(k, landing)
        assert hf == {y//2 for y in ht if y % 2 == 0 and y//2 >= edge}
        assert hl == {y for y in ht if y % 27 == 20}
        for step, w, h, best in ((shortcut, wt, ht, bt), (fall, wf, hf, bf),
                                 (landing, wl, hl, bl)):
            if k <= 8:
                unpruned(k, step, w, h, best)
            print(k, step.__name__, len(w)-2, len(h), *best)
    print("widths from starts below 32, including the initial and first empty layers")
    for step in (shortcut, fall, landing):
        print(step.__name__, *explore(5, step)[0])


if __name__ == "__main__":
    check()
