#!/usr/bin/env python3
"""Count live shortcut parity prefixes. Exhaust the actual inputs only through 2^20."""

from collections import Counter
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def word_counts():
    """W[t] counts words with 3^o > 2^j at each nonempty prefix j <= t."""
    row, counts = [1], [1]
    for j in range(1, 65):
        new = [0] * (j + 1)
        for o in range(j + 1):
            if 317*o >= 200*j:
                assert 3**o > 2**j
                new[o] = (row[o] if o < j else 0) + (row[o-1] if o else 0)
            else:
                # Upper bound on 2*T(v)/v at an odd input v >= 2^14.
                assert 49153**o < 16384**o * 2**j
        row = new
        counts.append(sum(row))
    return counts


def first_drop(x):
    """Replay until the first actual drop. Compare both tests through 64."""
    v, odds = x, 0
    for j in range(1, 301):
        if v % 2:
            v = (3*v+1)//2
            odds += 1
        else:
            v //= 2
        if j <= 64:
            assert (v >= x) == (3**odds > 2**j)
        if v < x:
            return j
    raise AssertionError(f"no drop found for {x}")


def tree_nodes(w, k):
    # At depth j the representatives are 2,...,2^j + 1.
    return 1 + 2*sum(w[:k])


def replay_tree(w, k):
    """Directly split classes with the arithmetic guard, starting at x=2."""
    layer = [(2, 2, 1)]
    seen = 0
    for j in range(k + 1):
        seen += len(layer)
        d = 2**j
        live = [(x, y, s) for x, y, s in layer if not (y < x and s <= d)]
        assert all(2 <= x <= d+1 for x, y, s in layer)
        assert len(live) == w[j]
        assert seen == tree_nodes(w, j)
        if j == k:
            break
        layer = []
        for x, y, s in live:
            for u, v in ((x, y), (x+d, y+s)):
                if v % 2:
                    layer.append((u, (3*v+1)//2, 3*s))
                else:
                    layer.append((u, v//2, s))
    print(f"Split tree replay to depth {k}: {seen} nodes")


def exhaust(w):
    hist = Counter()
    missed_at_own_depth = {14: 0, 20: 0}
    record, witness = 0, 0
    for k in (14, 20, 64):
        extra = 2**k+1
        assert extra % 3 == 2 and first_drop(extra) == 2
    for x in range(2, 2**20 + 1):
        t = first_drop(x)
        hist[t] += 1
        if t > record:
            record, witness = t, x
        for k in missed_at_own_depth:
            if x <= 2**k and t > k and x % 3 != 2 and x % 9 != 4:
                missed_at_own_depth[k] += 1
        if x not in (2**14, 2**20):
            continue
        k = x.bit_length()-1
        # Every word at depth j occurs 2^(k-j) times through 2^k.
        # The input 1 is missing. Its coefficient first crosses at j=2.
        for j in range(1, k+1):
            count = (2*w[j-1]-w[j]) * 2**(k-j) - int(j == 2)
            assert hist[j] == count
        left = [sum(num for j, num in hist.items() if j > h)
                for h in (k, 64, 128)]
        assert left[0] == w[k]
        result = (*left, record, witness, missed_at_own_depth[k])
        expected = {14: (734, 23, 0, 105, 10087, 405),
                    20: (27328, 1483, 50, 183, 1027431, 15171)}
        assert result == expected[k]
        print(f"2..2^{k}: live at k/64/128 = {left}, "
              f"max first drop {record} at {witness}, "
              f"live at k after mod 3/9 exclusions {missed_at_own_depth[k]}")


if __name__ == "__main__":
    w = word_counts()
    last_only = sum(comb(64, o) for o in range(65) if 317*o >= 200*64)
    assert last_only == 302210786238405829
    assert w[64] == 27542195013871668
    assert tree_nodes(w, 64) == 61870109686701001
    print("64-step last-score test only:", last_only)
    print("depth, live words, calls in split tree before tail work")
    for k in (14, 18, 20, 24, 32, 40, 48, 56, 64):
        print(k, w[k], tree_nodes(w, k))
    replay_tree(w, 20)
    exhaust(w)
