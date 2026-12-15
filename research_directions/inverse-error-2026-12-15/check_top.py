"""Cross-check Chapter 59. A row is the retained quotient, not a parity word.

Run with Python 3.10+. Only the standard library is needed. The forward
search below reverses the direction of the Lean computation.
"""
from functools import reduce
from operator import or_
from random import Random

SIZE = 1 << 17
HORIZON = 13  # edges, hence 14 values


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def allowed(u):
    return 64 <= u < SIZE and not u & 32


def check_graph():
    keep = bytearray(map(allowed, range(SIZE)))
    back, forward = keep, keep
    print("steps   starts   ends")
    print(f"{0:5d} {sum(back):8d} {sum(forward):6d}")
    for k in range(1, HORIZON+1):
        starts, ends = bytearray(SIZE), bytearray(SIZE)
        for u, valid in enumerate(keep):
            if not valid:
                continue
            for v in (u//2, 3*u//2, 3*u//2+1):
                if v < SIZE:
                    starts[u] |= back[v]
                    ends[v] |= forward[u] & keep[v]
        forward, back = ends, starts
        print(f"{k:5d} {sum(back):8d} {sum(forward):6d}")
        assert any(forward) == any(back) == (k < HORIZON)
    assert not any(forward)


def check_small():
    total = 0
    for b in range(5):
        unit = 1 << b
        cap = unit << 12
        for start in range(cap):
            x = start
            total += 1
            for _ in range(HORIZON+1):
                if x < unit or x >= cap or x & unit:
                    break
                x = step(x)
            else:
                raise AssertionError((b, start))
    print(total, "actual starts across positions 0 to 4")


def window(x, length):
    rows = []
    for _ in range(length):
        rows.append(x)
        x = step(x)
    return max(rows), reduce(or_, rows)


def check_examples():
    for x, n, h, b in ((164022, 13, 788210, 8), (14563, 14, 32768, 3)):
        peak, mask = window(x, n)
        print(f"start {x}, values {n}, peak {peak}, OR {mask:b}, missing {b}")
        assert peak == h and not mask & (1 << b)
    rng = Random(140012)
    for _ in range(1000):
        x = rng.getrandbits(rng.randrange(1, 4097)) or 1
        peak, mask = window(x, rng.randrange(14, 101))
        width = peak.bit_length()
        cutoff = max(width-12, 0)
        assert mask >> cutoff == ((1 << width)-1) >> cutoff
    print("1000 additional windows checked")


if __name__ == "__main__":
    check_graph()
    check_small()
    check_examples()
