"""Cross-check Chapter 60 with standard Python (3.10 or later).

The graph test uses two byte arrays, independent of the position b. For
gap six, where the graph retains walks forever, check the rows left after
five and seven steps. The constructive tests below use exact integers.
"""
from functools import reduce
from operator import and_, or_

DELAY = (0, 0, 1, 4, 6, 10, None, 20, 15, 22, 20, 33)


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def table(j):
    cap = 8 << j
    back = bytearray(u >= 16 and not u & 8 for u in range(cap))
    for k in range(1, (DELAY[j] if j != 6 else 7)+1):
        updated = bytearray(cap)
        for u in range(16, cap):
            if not u & 8:
                v = 3*u//2
                updated[u] = back[u//2] | back[v % cap] | back[(v+1) % cap]
        back = updated
        if j == 6 and k == 5:
            assert sum(back) == 20
            assert all(not (back[u] and back[u//2]) for u in range(cap))
            print("gap 6 after five steps:", sum(back), "rows, no even edge between them")
        elif j != 6:
            assert any(back) == (k < DELAY[j])
    rows = [u for u in range(cap) if back[u]]
    if j == 6:
        assert rows == [214, 215, 322, 323, 484, 485]
        print("after seven:", rows)
    else:
        assert not rows
        print("gap", j, "empty after", DELAY[j])


def direct():
    tested = 0
    for b in range(3):
        for j in range(1, 12):
            cap = 1 << (b+j)
            d = b+6 if j == 6 else DELAY[j]
            for x in range(cap):
                tested += 1
                y = x
                for _ in range(d+1):
                    if y < 1 << b or y & (1 << b):
                        break
                    y = step(y) % cap
                else:
                    raise AssertionError((x, b, j))
    assert tested == 28658
    print(tested, "direct cases")
    assert 4 * 3**7 * 2**57 < 3**45


def copy_path(y, top, n):
    """Choose high digits one at a time to keep position top clear."""
    size = 1 << top
    assert y < size
    x, z, h = y, y, 0
    for i in range(1, n+1):
        h += z & 1
        z = step(z)
        if z & size:
            x += size << i
            z += size * 3**h
    rows = [x]
    for _ in range(n):
        rows.append(step(rows[-1]))
    assert rows[-1] == z and not reduce(or_, rows) & size
    return rows


def examples():
    for n in range(201):
        b = (19*3**n-1).bit_length()
        cap = 64 << b
        y = (8*cap//(19 << n)+1) * (1 << n) - 1
        rows = copy_path(y, b+6, n)
        assert reduce(and_, rows) & (8 << b)
        assert not reduce(or_, rows) & (1 << b)
        assert (rows[-1]+1) << n == 3**n*(rows[0]+1)
    print("maximal shifted gains with a set middle bit through 200 steps")

    y = 49395697087
    lap = [y]
    for _ in range(7):
        lap.append(step(lap[-1]) % (1 << 37))
    assert lap[-1] == y and len(set(lap)) == 7
    print("W38 lap:", *lap)
    for k in range(1, 101):
        rows = copy_path(y, 37, k*7)
        assert not reduce(or_, rows) & (1 << 25)
        assert rows[-1] & (1 << 35)
        assert rows[0] * 4**k <= rows[-1]
    print("100 exact gain examples at gap twelve")


if __name__ == "__main__":
    for j in range(1, 12):
        table(j)
    direct()
    examples()
