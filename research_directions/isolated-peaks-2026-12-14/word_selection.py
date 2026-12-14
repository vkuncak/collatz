"""Compare two ways of rejecting a shortcut parity word.

No packages or stored results are used.  The independent small test takes
every start v < 2^t to every deadline s <= t.  The tree keeps only words
that survive the earlier tests and one entry per ternary residue.
"""
from collections import defaultdict


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def direct(t):
    # At the least binary representative any winning rival starts below
    # 2^t, even if it has more rises.  See Multiplier.rival_small.
    best = {}
    end = []
    for v in range(1 << t):
        y, a = v, 0
        for s in range(t + 1):
            score = (3**a << (t - s), -v)
            if y not in best or best[y] < score:
                best[y] = score
            if s == t:
                end.append((y, a, score))
            a += y % 2
            y = step(y)
    return {(a, y): v for v, (y, a, score) in enumerate(end) if score == best[y]}


def climb(t):
    # A separate control that compares only with the empty path.
    counts = {0: 1}
    for i in range(1, t + 1):
        children = defaultdict(int)
        for a, number in counts.items():
            for b in (a, a + 1):
                if 3**b >= 1 << i:
                    children[b] += number
        counts = children
    return sum(counts.values())


def winning_layers(depth, cross_check):
    p3 = [3**j for j in range(depth + 1)]
    # Given r fewer rises, a strict win requires saving at least
    # floor(log2(3^r))+1 steps. Integer arithmetic handles r=0 too.
    saved = [v.bit_length() for v in p3]
    earliest = [{} for _ in p3]
    earliest[0][0] = 0
    live = {(0, 0): 0}
    for t in range(1, depth + 1):
        next_live = {}
        for (a, y), u in live.items():
            for v, z in ((u, y), (u + (1 << (t - 1)), y + p3[a])):
                h, dest = a + z % 2, step(z)
                assert dest < p3[h]
                beaten = False
                for r in range(h + 1):
                    last = t - saved[r]
                    if last < h - r:
                        break  # Larger r decrease last at least as fast.
                    if earliest[h-r].get(dest % p3[h-r], t) <= last:
                        beaten = True
                        break
                if beaten:
                    continue
                key = (h, dest)
                if key not in next_live or v < next_live[key]:
                    next_live[key] = v
        live = next_live
        if t <= cross_check:
            assert live == direct(t)
        for h, y in live:
            assert y not in earliest[h]
            earliest[h][y] = t
        yield t, live


def level_counts(depth, cross_check):
    print("time | pass empty path | survive rivals | least binary representative")
    for t, live in winning_layers(depth, cross_check):
        print(f"{t:4} | {climb(t):15} | {len(live):14} | {min(live.values()):5}")


if __name__ == "__main__":
    level_counts(depth=22, cross_check=12)
