"""Examples and integer inequalities for TWO.md. No trajectory cutoff."""
from collections import Counter

from two import blocks, least_two
from least import affine, least_index, least_section

if not __debug__:
    raise RuntimeError("Enable assertions")


def follow(x, word):
    assert x % 27 == 20
    for i, bit in enumerate(word):
        assert x % 2 == int(bit) and (not i or x % 27 != 20) and x > 1
        x = (3*x+1)//2 if x % 2 else x//2
    assert x % 27 == 20
    return x


def concrete(d):
    assert d % 64 == 25
    q = (3**d-3)//4
    f = (9*q-40)//64
    p = (16*q-15)//27
    g = (8*p-1)//9
    assert follow(27*q+20, "001100") == 27*f+20
    assert least_section(f) == (27*p+20, "1000101101")
    assert least_section(p) == (27*g+20, "101")
    assert (4*f+3) % 243 == 95 and (4*p+3) % 9 == 8
    r = least_index(q)
    assert r < f < g < p < q
    optimum, middle = least_two(27*f+20)
    assert optimum <= 27*r+20
    if d == 25:
        assert (optimum, middle) == (27*r+20, 27*q+20)
        print("Target index", f, "greedy pair", g, p, "better pair", r, q)


def construct(t):
    assert t % 2 and t >= 101
    word = "01"*((t-3)//2)+"101"
    a, c, m = affine(word)
    residue = -c*pow(a, -1, m) % m
    scale = 3**(12*t+3)
    w = (4*residue+1)*pow(scale, -1, 4*m) % (4*m)
    if not w % 3:
        w += 4*m
    assert 0 < w < 8*m and w % 3
    q = (scale*w-1)//4
    y = follow(q, word)
    assert (4*y+1) % 27 == 0 and (4*y+1) % 81
    assert y*y > 2**(37*t)*w*w and y < 2**(20*t)
    cheap, path = least_section(q//27)
    assert follow(cheap, path) == q and cheap*2**(6*t) < y
    p, short = least_section(y//27)
    r, first = least_section(p//27)
    assert follow(p, short) == y and follow(r, first) == p
    assert len(short) < t and (4*p+1) % 3**(t+2)
    assert 2**(len(short)+len(first))*y**5 <= 2**(4*t)*r**5
    assert r**4 > y*cheap**4
    data = Counter()
    assert least_two(y, data) == (cheap, q)
    print("t", t, "target bits", y.bit_length(), "greedy bits", r.bit_length(),
          "optimal source bits", cheap.bit_length(), dict(data))


def forward(x):
    while True:
        x = (3*x+1)//2 if x % 2 else x//2
        if x == 1 or x % 27 == 20:
            return x


def scan():
    # The first time a target is reached gives its exact minimum.
    first = {}
    for x in range(20, 27*14000, 27):
        p = forward(x)
        if p != 1:
            first.setdefault(forward(p), (x, p))
    for y in range(20, 27*512, 27):
        assert least_two(y) == first[y]
    print("Direct scan of 14000 section sources agrees on all 512 targets")


if __name__ == "__main__":
    scan()
    for d in (0, 1, 20, 252, 1000):
        limit = d+1500
        times = []
        for u, v, m in blocks(d, limit):
            assert m == min(abs(t-d) for t in range(u, v+1))
            assert v-u <= m//6
            times.extend(range(u, v+1))
        assert sorted(times) == list(range(1, limit+1))
    for d in (0, 6, 500):
        y = 27*((3**(2*d+1)-3)//4)+20
        x, p = least_two(y)
        assert forward(x) == p and forward(p) == y
    assert 3**12 > 2**19 and 5*3**25 < 4*2**40
    assert 100**2*4**101 < 5**101
    assert pow(3, 64, 256) == 1 and (3**25-3)//4 % 64 == 40
    for d in (25, 89, 153, 409):
        concrete(d)
    for t in (101, 501, 3001):
        construct(t)
