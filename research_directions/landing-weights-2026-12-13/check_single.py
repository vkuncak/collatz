"""Exact checks for the single-gap examples in SINGLE.md."""

if not __debug__:
    raise RuntimeError("Enable assertions")


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def construct(r):
    word = "1"*6 + "010" + "1"*r + "01"
    h = word.count("1")
    # T^t n = (3^h n+C)/2^t on the prescribed prefix.
    C = 0
    for i, bit in enumerate(word):
        if bit == "1":
            C = 3*C+2**i
    t, M = len(word), 3*h
    u = ((C+2**t)*pow(2, -M-t, 3**h)) % 3**h or 3**h
    y = 2**M*u-1
    n, rem = divmod(2**t*y-C, 3**h)
    assert rem == 0 and 32 < n < 2**(4*r+35)
    path = [n]
    for bit in word:
        assert path[-1] % 2 == int(bit)
        path.append(T(path[-1]))
    assert path[-1] == y
    return path


def flags(x):
    v, score, mark, hard = x, 0, True, True
    for _ in range(x.bit_length()-1):
        score += 2 if v % 2 else -3
        v = T(v)
        mark &= score > 0
        hard &= v >= x
    return mark, hard


def arrivals(y, t, B):
    """Exact inverse search for inputs in [1,B] reaching y in at most t steps."""
    seen, frontier = set(), {y}
    for remaining in range(t, -1, -1):
        prev = set()
        for x in frontier:
            if x <= B:
                seen.add(x)
            if not remaining or 2**remaining*(x+1) > 3**remaining*(B+1):
                continue
            prev.add(2*x)
            if x % 3 == 2:
                prev.add((2*x-1)//3)
        frontier = prev
    return seen


def check(r):
    p = construct(r)
    n, y, a, b = p[0], p[-1], 8, r+11
    assert len(p) == b+1
    assert [i for i in range(a, b+1) if p[i] % 27 == 20] == [a, b]
    k = (y-20)//27
    assert (4*k+3) % 3**(r-2) == 0 and (4*k+3) % 3**(r-1) != 0
    assert all(v > 2*n for v in p[a-1:])
    assert arrivals(p[a-1], a-1, 2*n) == arrivals(y, b, 2*n)
    marks = list(range(a+1, b-3)) + [b-1, b]
    assert len(marks) == r+1
    for i in range(a-1, b+1):
        assert flags(p[i]) == (i in marks, i in marks)
    assert all(p[i] < p[j] for i, j in zip(marks, marks[1:]))
    for _ in range(a-1):
        p.append(T(p[-1]))
    assert len(set(p)) == len(p)
    return n.bit_length()


if __name__ == "__main__":
    for r in (*range(2, 33), 64, 128, 256):
        bits = check(r)
    print("Matched both bounds for r = 2,...,32,64,128,256")
    print("Largest example:", bits, "input bits and", r, "unshifted misses")
