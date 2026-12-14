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


if __name__ == "__main__":
    main()
