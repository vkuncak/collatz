"""Exact checks for COMPETITION.md. No assumption on survival beyond each sample."""

from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def path(x, k):
    balance = odds = 0
    bits = []
    while balance < k and x != 1:
        bit = x % 2
        odds += bit
        balance += 2*bit-1
        bits.append(str(bit))
        x = T(x)
    if x == 1:
        return
    assert x % 9 == 8
    return x, ''.join(bits)


def offset(word):
    C = h = 0
    for i, bit in enumerate(word):
        if bit == '1':
            C = 3*C + 2**i
            h += 1
    return Q(C, 3**h)


def cap(k, e):
    return (3-Q(2, 3)**k)*Q(4, 3)**e - 2


def verify(n, m, k, w, v):
    X, Y = 9*n-1, 9*m-1
    t = ((n-m)&-(n-m)).bit_length()-1
    d = (n-m) >> t
    assert t < min(len(w), len(v)) and w[:t] == v[:t] and w[t] != v[t]
    y, z = X, Y
    for _ in range(t):
        y, z = T(y), T(z)
    h = w[:t].count('1')
    assert y-z == 9*3**h*d and 1 <= d <= (n-1)//2**t
    e, f = w.count('0'), v.count('0')
    a, b = offset(w), offset(v)
    r = Q(4, 3)**(f-e)
    assert Y+b == r*(X+a)
    assert z+offset(v[t:]) == r*(y+offset(w[t:]))
    level = 0
    for bit in v:
        level += 1 if bit == '1' else -1
        assert level >= -1
    assert 0 < b <= cap(k, f)
    if f >= e:
        assert cap(k, e) >= 9*(n-m)+a+(1-1/r)*(Y-2)
        assert Q(4, 3)**e > 3*2**t*d
    else:
        assert 9*(n-m) < (1-r)*X + 3*Q(4, 3)**f
    if f == e:
        assert offset(v[t:])-offset(w[t:]) == 9*3**h*d
        assert 2**v[t:].count('0') > 9*3**h*d
    return (f > e) - (f < e)


if __name__ == '__main__':
    for k in range(1, 12):
        for e in range(12):
            word = '01'*e+'1'*k
            assert offset(word) == cap(k, e)
    counts, examples = Counter(), {}
    for k in range(1, 11):
        first = {}
        for n in range(1, 4097):
            result = path(9*n-1, k)
            if result is None:
                continue
            x, w = result
            m, v = first.setdefault(x, (n, w))
            if m != n:
                kind = verify(n, m, k, w, v)
                counts[kind] += 1
                examples.setdefault(kind, (k, n, m, w, v))
    print("132 extremal words checked")
    print("least competitor shorter, tied, longer:", [counts[i] for i in (-1,0,1)])
    for kind in sorted(examples):
        print(kind, examples[kind])
