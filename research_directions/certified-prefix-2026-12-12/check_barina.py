#!/usr/bin/env python3
"""Rebuild the 16-bit map, and count the first-run sieve without a full scan."""

from collections import Counter
from hashlib import sha256

from check_survivors import word_counts

if not __debug__:
    raise RuntimeError("Enable assertions")


def rebuild():
    # Independent reconstruction. A previous path can itself have dropped.
    out = bytearray(8192)
    first = {}
    prefix = mergers = 0
    for r in range(65536):
        y, s, live = r, 1, True
        for j in range(1, 17):
            if y % 2:
                y = (3*y+1)//2
                s *= 3
            else:
                y //= 2
            if s < 2**j:
                live = False
        prev = first.setdefault((s, y), r)
        if not live:
            continue
        prefix += 1
        a = ((r+1) & -(r+1)).bit_length()-1
        two_even = a+2 <= 16 and 3**a*((r+1) >> a) % 4 == 1
        assert (prev < r) == two_even
        if prev < r:
            assert prev == r-1
            mergers += 1
        else:
            out[r//8] |= 1 << (r%8)
    digest = sha256(out).hexdigest()
    # xbarin02/collatz-sieve esieve-16.map, Git blob a722fb4d0d6df79c7408456ddd6249438f882216.
    assert digest == "f819daf6fbbdcb7ebe3da376ead93255d927e630d4df8876e830fc8fd1ba392e"
    assert (prefix, mergers, sum(b.bit_count() for b in out)) == (2114, 394, 1720)
    print("esieve-16.map", digest)
    print("live, adjacent mergers, kept", prefix, mergers, prefix-mergers)


def retained():
    # Count surviving words that have not begun with 1^a00.
    # phase 0 = all odd, 1 = one even just taken, 2 = safe from this test.
    row = Counter({(0, 0): 1})
    counts = [1]
    for j in range(1, 65):
        new = Counter()
        for (o, phase), n in row.items():
            for odd in (0, 1):
                if phase == 1 and not odd:
                    continue
                if 3**(o+odd) < 2**j:
                    continue
                p = (0 if odd else 1) if phase == 0 else 2
                new[o+odd, p] += n
        row = new
        counts.append(sum(row.values()))
    return counts


def tree_calls(k, kept):
    # The k-1 non-merged seeds have a=2,...,k. A surviving word
    # at depth j has entered a seed iff it is neither 1^j nor 1^(j-1)0.
    return k-1 + 2*sum(kept[j]-2 for j in range(4, k))


def replay(k):
    # Check the exact representatives of PrefixMerge.lean including
    # long-run overhang. Use ordinary shortcut steps for all suffixes.
    calls = tails = extra = maximum = 0
    for a in range(2, k+1):
        for b in (1, 3):
            if 3**a*b%4 == 1:
                continue
            x = 2**a*b-1
            y, s = x, 1
            for _ in range(a+2):
                y, s = ((3*y+1)//2, 3*s) if y%2 else (y//2, s)
            stack = [(a+2, x, y, s)]
            while stack:
                j, x, y, s = stack.pop()
                calls += 1
                if j >= k:
                    if x%3 == 2 or x%9 == 4 or y < x:
                        continue
                    tails += 1
                    extra += int(x > 2**k)
                    t = 0
                    while y >= x:
                        y = (3*y+1)//2 if y%2 else y//2
                        t += 1
                        assert t <= 400
                    maximum = max(maximum, t)
                elif y >= x or s > 2**j:
                    for u, v in ((x, y), (x+2**j, y+s)):
                        w, z = ((3*v+1)//2, 3*s) if v%2 else (v//2, s)
                        stack.append((j+1, u, w, z))
    return calls, tails, extra, maximum


if __name__ == "__main__":
    rebuild()
    total, kept = word_counts(), retained()
    print("k, prefix survivors, kept after first-run sieve at k, seeded tree calls")
    for k in (16, 20, 22, 24, 28, 32, 34, 48, 64):
        print(k, total[k], kept[k], tree_calls(k, kept))
        if k <= 24:
            actual = replay(k)
            assert actual[0] == tree_calls(k, kept)
            print("  calls, tails, tails above cutoff, max extra steps", *actual)
