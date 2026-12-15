"""Independent diagnostics for Chapter 62. Python 3.10+, standard library.

Enumerate the small functional graphs using an array of one byte per state.
For the five reference orbits derive the low digits using a modular inverse,
independently of the sample witnesses in Lean.
"""
from functools import reduce
from operator import or_
from collections import deque

MASK = (1 << 64)-1
FIVE = (12, 25, 37, 50, 62)
SEEDS = {8: (47,), 10: (47,), 11: (91,), 12: (703, 1471)}


def shortcut(x):
    return (3*x+1)//2 if x & 1 else x//2


def wrap(b, x):
    # b is the top bit index in a (b+1)-bit register.
    return ((3*x+1) % (2 << b))//2 if x & 1 else x//2


def low(b, x):
    return x == 0 or (b >= 2 and x <= 2)


def check_small():
    total = 0
    print("bit    last arrival    cycle lengths outside the tiny set")
    for b in range(16):
        cap = 1 << b
        total += cap
        seen = bytearray(cap)
        last = 0
        cycles = []
        for x in range(cap):
            y = x
            path = []
            while not seen[y]:
                path.append(y)
                seen[y] = 1
                y = wrap(b, y)
            if y in path and not low(b, y):
                lap = path[path.index(y):]
                assert len(set(lap).intersection(SEEDS.get(b, ()))) == 1
                cycles.append(len(lap))
            y = x
            for i in range(1+(110 if b <= 12 else 140)):
                if low(b, y) or y in SEEDS.get(b, ()):
                    last = max(i, last)
                    break
                y = wrap(b, y)
            else:
                raise AssertionError((b, x))
        assert len(cycles) == len(SEEDS.get(b, ()))
        print(f"{b:3d} {last:15d}    {sorted(cycles)}")
    assert total == 65535
    print(total, "starting states")


def window(t, x):
    values = [x]
    for _ in range(t):
        values.append(shortcut(values[-1]))
    return values


def holes(values):
    bits = reduce(or_, values)
    return tuple(b for b in range(64) if not bits & (1 << b))


def sample(b, r):
    p, y, h, c = 0, r, 0, 0
    while True:
        if y & 1:
            c = 3*c+(1 << p)
            h += 1
        p += 1
        y = wrap(b, y)
        if y == r:
            break
        assert p <= 37
    m = 1 << (b+91)
    x = -c * pow(3**h-2**p, -1, m) % m
    values = window(90, x)
    assert x % (2 << b) == r and b in holes(values)
    missing = holes(values[:32])
    assert missing == (FIVE if r == 1471 else (b,))
    print("bit", b, "phase", r, "representative", x, "missing", missing)


def sharp():
    for k in (65, 66, 100, 200, 400, 800):
        n = 7*k
        j = (62+n-6)//25+1
        x = 64*((2**(25*j)-1)//601)-1
        values = window(n, x)
        assert values[-1] >= 4**k*x and holes(values) == FIVE
        print(n, "steps, starting bits", x.bit_length(),
              "ending bits", values[-1].bit_length(), "missing", FIVE)


def local():
    # Deliberately use cases with known late overflows. The first five
    # thousand uniform pseudorandom starts tried gave no eligible events.
    # Inputs below were found by spacing trials by the golden ratio.
    trials = [310163, 930489, 951914, 990167, 1017822, 1053738, 1533699,
              1545061, 1680663, 1867482]
    hits = 0
    for r in trials:
        x = ((r * 11400714819323198485) & MASK) >> 1
        start = x
        values = deque(maxlen=201)
        times = []
        for i in range(1001):
            if x <= 1:
                break
            values.append(x)
            if shortcut(x) >= 1 << 63:
                times.append(i)
                if i >= 200:
                    assert reduce(or_, values) & 65535 == 65535
                    assert reduce(or_, list(values)[-46:]) >> 52 == 2047
                    hits += 1
            x = wrap(63, x)
        assert x == 1 and times and max(times) >= 200
        if r == 1533699:
            assert start == 1019290753913287583 and times == [246] and i == 506
        print("W64", start, "overflow inputs", times, "exit at", i)
    print("tested late overflows:", hits)


if __name__ == "__main__":
    check_small()
    for bit, states in SEEDS.items():
        for seed in states:
            sample(bit, seed)
    sharp()
    local()
