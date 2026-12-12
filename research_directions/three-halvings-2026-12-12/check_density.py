"""Exact word counts and finite checks for DENSITY.md. Standard Python only."""
from collections import defaultdict
from functools import cache

MOD = 3**7
SCALE = 3**4
INV2 = pow(2, -1, MOD)
SEED = -pow(4, -1, MOD) % MOD
BASE = 2**20


@cache
def costs():
    """D[a] is 81 times the capped incoming slope at a."""
    previous = {}
    for depth in range(3, 8):
        scale = 3**(depth - 3)
        modulus = 27 * scale
        current = {}
        for a in range(1, modulus):
            if a % 3 == 0:
                continue
            cost = (2**18) * scale
            for e in range(18):
                v = a << e
                if v % 27 == 20:
                    cost = min(cost, scale << e)
                if depth > 3 and v % 3 == 2:
                    b = ((2*v - 1)//3) % (modulus//3)
                    if b % 3:
                        cost = min(cost, previous[b] << (e+1))
            current[a] = cost
        previous = current
    return {a: min(43*SCALE, c) for a, c in previous.items()}


def next_pair(a):
    return a * INV2 % MOD, (3*a + 1) * INV2 % MOD


def counts(n, selected=None):
    """Yield counts at each prefix length i, discarding unfinished splits.

    For selected=(row, r) seed just that row and exact run.
    With r=None include all lengths for the selected row.
    All prefixes use the same M=max(2^20,64*n).
    """
    assert n >= 11
    if selected is not None:
        row, r = selected
        assert row in ("A", "B") and (r is None or r >= (6 if row == "A" else 7))
    M = max(BASE, 64*n)
    D = costs()
    minimum, maximum = min(D.values()), max(D.values())
    nxt = {a: next_pair(a) for a in D}
    powers = [M * 3**j for j in range(n+1)]
    curr = {}
    for i in range(11, n+1):
        stage = defaultdict(lambda: defaultdict(int))
        for j, cs in curr.items():
            lo, hi = stage[j], stage[j+1]
            for a, count in cs.items():
                b, c = nxt[a]
                lo[b] += count
                hi[c] += count
        if selected is None or selected in (("A", None), ("A", i-5)):
            stage[i-4][SEED] += 1
        if i >= 14 and (selected is None or selected in (("B", None), ("B", i-7))):
            stage[i-5][SEED] += 1
        curr = {}
        for j, cs in stage.items():
            threshold = (((M-15*i) * SCALE << i) - 1)//powers[j] + 1
            if threshold <= minimum:
                curr[j] = cs
            elif threshold <= maximum:
                survivors = {a: count for a, count in cs.items() if D[a] >= threshold}
                if survivors:
                    curr[j] = survivors
        yield i, sum(sum(cs.values()) for cs in curr.values())


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def check_small():
    # Exactly S intersect {x : v2(x)=3} is 344 + 432*N.
    for x in range(344, BASE, 432):
        for _ in range(1000):
            if x == 1:
                break
            x = T(x)
        assert x == 1


def brute(n):
    """Directly traverse each length-n class, independently of the recursion."""
    assert 14 <= n <= BASE//64
    total = unfinished = 0
    prefix = {}
    for h in range(2**(n-4)):
        x = 344 + 432*h
        assert x % 27 == 20 and x % 16 == 8
        y = x
        word = ""
        for _ in range(n):
            word += str(y % 2)
            y = T(y)
        if word.startswith("000111111"):
            row, start = "A", 3
        elif word.startswith("00010" + "1"*7):
            row, start = "B", 5
        else:
            continue
        k = word.find("0", start)
        if k == -1 or k+1 == n:
            unfinished += 1
            continue
        if word[k+1] != "1":
            continue
        y, j = x, 0
        valid = True
        for i, b in enumerate(word, start=1):
            j += int(b)
            y = T(y)
            if i == k+2:
                assert y % MOD == SEED
            if i >= k+2 and costs()[y % MOD] * 3**j * BASE < SCALE * (BASE-15*i) * 2**i:
                valid = False
            if i == k+6 and k-start == (6 if row == "A" else 7) and not valid:
                prefix.setdefault(row, set()).add(word[k+2:i])
        total += valid
    assert unfinished == 4
    if n >= 18:
        assert prefix == {row: {"0000", "1100"} for row in "AB"}
    return total


def main():
    check_small()
    D = costs()
    assert min(D.values()) == 16 and max(D.values()) == 43*SCALE
    a = SEED
    for value in (81, 54, 36, 24, 16):
        assert D[a] == value
        a = next_pair(a)[1]
    expected = {
        14: 16,
        20: 693,
        32: 896677,
        64: 489586780616273,
        128: 379597656512431423861869836841021,
        256: 575476892274754460813406247171078025411725306932713853241088995840095,
    }
    assert brute(20) == expected[20]
    for i, c in counts(256):
        if i in expected:
            assert c == expected[i]
            print("clock", i, "completed", c, "fraction including tail", (c+2)/2**(i-4))
    assert (expected[256]+4) * 221000 * 512 < 9 * 2**252
    for row, r, start, c32, c64 in (
        ("A", 6, 11, 190364814, 115700285794128666),
        ("B", 7, 14, 219805536, 137147562714669654),
    ):
        by_length = dict(counts(start + 64, (row, r)))
        assert by_length[start+4] == 14
        assert by_length[start+32] == c32
        assert by_length[start+64] == c64
        print("row", row, "r", r, "32 extra", c32, "64 extra", c64)


if __name__ == "__main__":
    main()
