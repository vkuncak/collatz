"""Examples and exact inverse searches for PADDED.md."""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def jumps():
    for t, h in [(1, 1), (3, 2), (6, 4), (11, 7)]:
        for bits in product("01", repeat=t):
            w = "".join(bits)
            if w.count("1") != h:
                continue
            if all(5*w[:i].count("1")-3*i >= 5*h-3*t for i in range(1, t+1)):
                assert all(3**w[:i].count("1") > 2**i for i in range(1, t+1))
                yield w


def make(u, c, slack):
    m = len(u)
    bound = c + slack + 2*m + 4
    a, p = 7*bound, 5*bound
    w = "1"*a + "0" + "1"*p + "0" + "1"*(2*m) + u
    j = len(w)
    assert j == 27*m + 12*(c+slack) + 50
    k = 3**w.count("1")
    d = 0
    for i, bit in enumerate(w):
        if bit == "1":
            d *= 3
        else:
            d += 1 << i
    q = (d * pow(2, -4*j, k)) % k or k
    x = ((q << (4*j)) - d)//k - 1
    y = (q << (3*j)) - 1
    assert 2**(2*j-1) < x < 2**(4*j)
    return x, y, a, w


def states(x, steps):
    out = [x]
    for _ in range(steps):
        x = (3*x+1)//2 if x % 2 else x//2
        out.append(x)
    return out


def incoming(y, steps, cap):
    # Bound a state with i reverse steps left by the all-ones maximum
    # from cap in i steps. This prunes no path from a monitored source.
    upper = [((cap+1)*3**i >> i)-1 for i in range(steps+1)]
    todo = [(y, steps)]
    while todo:
        v, i = todo.pop()
        if v > upper[i]:
            continue
        if v <= cap:
            yield v, steps-i
        if i:
            todo.append((2*v, i-1))
            if v % 3 == 2:
                todo.append(((2*v-1)//3, i-1))


def check(words, c, slack, search=False):
    u = "".join(words)
    x, y, a, w = make(u, c, slack)
    j = len(w)
    deadline = y.bit_length()-1
    orbit = states(x, j+max(deadline, 3*j))
    assert orbit[j] == y and min(orbit[1:j+1]) > x
    assert len(set(orbit[:2*j+slack+1])) == 2*j+slack+1
    assert "".join(str(v % 2) for v in orbit[:j]) == w
    i = j-len(u)
    for part in words:
        assert a+2 <= i and w[i:i+len(part)] == part
        end = i+len(part)
        assert min(orbit[i+1:i+orbit[i].bit_length()]) > orbit[i]
        for k in range(i+1, end):
            assert end-k <= orbit[k].bit_length()-1
            assert 5*w[k:end].count("1") <= 3*(end-k)
        i = end
    assert i == j and min(orbit[j+1:j+deadline+1]) > y
    if not search:
        return
    arms = list(incoming(y, j+slack, x << c))
    assert arms
    for b, clock in arms:
        cut = clock-j+a+2
        assert 0 <= cut <= a+2+slack and states(b, cut)[-1] == orbit[a+2]
    if (c, slack) == (1, 0):
        assert set(arms) == {(x, j), (orbit[1], j-1)}
    return len(arms)


if __name__ == "__main__":
    words = list(jumps())
    assert Counter(map(len, words)) == {1: 1, 3: 1, 6: 2, 11: 23}
    for w in words:
        check([w], 1, 0, search=True)
    print("All 27 single words have exactly the two predicted arrivals.")
    for w in words[:4]:
        print(w, check([w], 3, 2, search=True), "arrivals at B=8x and slack 2")
    check(words, 3, 2)
    print("All 27 jumps realized in order with the stated deadlines.")
