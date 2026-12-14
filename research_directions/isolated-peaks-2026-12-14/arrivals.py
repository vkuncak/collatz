"""Direct inverse search at a fixed number of odd inputs.

Work from the destination back to the first rise. A block of
a steps consists of a rise and a-1 falls. No reduction modulo
a power of three is used by the search.
"""
from collections import defaultdict


def paths(y, h, cap):
    if h == 0:
        yield 0, y
        return
    for a in range(1, cap-h+2):
        x, r = divmod((2**a)*y-1, 3)
        if r == 0:
            for k, start in paths(x, h-1, cap-a):
                yield a+k, start


def check_path(x, t, h, y):
    assert x % 2 == 1
    count = 0
    for _ in range(t):
        count += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
    assert x == y and count == h


def times(y, h, cap):
    entries = defaultdict(list)
    for t, x in paths(y, h, cap):
        check_path(x, t, h, y)
        entries[t].append(x)
    return dict(sorted(entries.items()))


def check_units(h):
    # Keep every lift of the original target by one more ternary digit.
    seen = checked = 0
    pairs = defaultdict(int)
    limit = 10 if h == 2 else 6
    for y in range(1, 3**(h+1)):
        if y % 3 == 0:
            continue
        cap = 23 if h == 2 else 2*h+15
        costs = times(y, h, cap)
        m = min(costs)
        unit = {t for t, xs in costs.items() if any(x % 3 for x in xs)}
        e = min(unit)
        special = (y+1) % 3**h == 0 or (2*y+1) % 3**h == 0
        if not special:
            gaps = [i for i in range(cap-m+1) if i+m not in unit]
            assert len(gaps) <= 2 and all(i < 6 for i in gaps)
            if len(gaps) == 2:
                assert sum(gaps) == 5
                pairs[tuple(gaps)] += 1
            for x in costs[m]:
                assert 2*x+1 in costs[m+1]
        if h >= 3 or not special:
            for d in range(6, 12):
                residues = defaultdict(set)
                for x in costs[m+d]:
                    residues[x >> d].add(x % 3)
                assert all(len(residues[x]) >= 2 for x in costs[m])
        assert m <= e <= m+2 and m+limit+5 <= cap
        assert all(t in unit for t in range(m+limit, cap+1))
        if h >= 3:
            for t in range(e, cap-4):
                failure = t in unit and t+5 not in unit
                top = t == h and (y+1) % 3**(h+1) == 0
                half = t == h+1 and (2*y+1) % 3**(h+1) == 0
                assert failure == (top or half)
                seen += failure
        checked += 1
    if h >= 3:
        assert seen == 2
    print(h, checked, limit, cap, seen if h >= 3 else "-")
    print("  nonexceptional pairs", sorted(pairs.items()))


def main():
    print("h target minimum | missing delays through the cutoff")
    for h in range(2, 6):
        counts = defaultdict(int)
        for y in range(1, 3**h):
            if y % 3 == 0:
                continue
            cap = 3*h+4
            costs = times(y, h, cap)
            m = min(costs)
            assert m+4 <= cap
            special = (y+1) % (3**h) == 0 or (2*y+1) % (3**h) == 0
            missing = tuple(k for k in range(cap-m+1) if m+k not in costs)
            assert missing == ((1, 3) if special else ())
            counts[missing] += 1
            if special:
                print(h, y, m, "|", missing)
        print("targets checked", sum(counts.values()), "through time", cap)
    print("Two rises to 17, first odd sources")
    for t, starts in times(17, 2, 12).items():
        print(t, sorted(starts))

    print("Coprime odd sources")
    print("h targets bound cutoff failures-of-delay-five")
    for h in range(2, 6):
        check_units(h)


if __name__ == "__main__":
    main()
