"""Check binary extensions at strict records of the shortcut maximum."""


def step(x):
    return x // 2 if x % 2 == 0 else (3*x+1) // 2


def path(x, t):
    rises = 0
    for _ in range(t):
        rises += x % 2
        x = step(x)
    return x, rises


def check(k, horizon):
    lo = 2**(k-1)
    ys = list(range(lo, 2*lo))
    best = 2*lo-1
    early = late = 0
    for t in range(1, horizon+1):
        ys = [step(y) for y in ys]
        high = max(ys)
        if high <= best:
            continue
        best = high
        for x, y in enumerate(ys, start=lo):
            if y != high:
                continue
            v = path(x, t)
            if t >= 4:
                early += 1
                assert x % 8 == 7 or x % 16 == 11
                for d in (6, 7):
                    rows = [z for z in range((x<<d)+1, (x+1)<<d, 2)
                            if path(z, 4+d) == path(x, 4)]
                    assert len({z % 3 for z in rows}) >= 2
                    assert all(path(z, t+d) == v for z in rows)
            if t > k:
                late += 1
                if k % 2 == 0:
                    assert x != 2*lo-1
                u = x
                while u % 2 == 1:
                    u = step(u)
                assert step(u) % 2 == 1
                assert path(2*x+1, t+1) == v
                assert all(path(64*x+b, t+6) == v for b in (21, 35, 49))
    return early, late, best


if __name__ == "__main__":
    print("All strict records through 128 steps, counting ties separately")
    print("bits winners-at-t>=4 winners-at-t>k largest-height")
    for bits in range(2, 14):
        print(bits, *check(bits, 128))
