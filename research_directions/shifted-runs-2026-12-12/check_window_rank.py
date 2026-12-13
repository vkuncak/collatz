"""Short checks of WINDOW_RANK.md. All examples use exact integer arithmetic."""
from collections import Counter
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")


def digits(x, b):
    result = []
    while x:
        x, d = divmod(x, b)
        result.append(d)
    return result


def bounded(words, k):
    return Counter(tuple(words[i:i+t]) for t in range(1, k+1)
                   for i in range(len(words)-t+1))


def padded(x, b, k):
    data = [0]*(k-1)+digits(x, b)+[0]*(k-1)
    out = Counter(tuple(data[i:i+k]) for i in range(len(data)-k+1))
    out.pop((0,)*k, None)
    return out


def difference(A, B, x, b, k):
    result = padded(A*x, b, k)
    result.subtract(padded(B*x, b, k))
    return result


def graph(A, B, b, k):
    # Vertices are (initial carry, input history).
    P = A*B
    vertices = [(c, w) for c in range(P)
                for w in product(range(b), repeat=k-1)]
    edges, total_in, total_out = {}, Counter(), Counter()
    for v in vertices:
        c, w = v
        for z in range(b):
            source = w+(z,)
            dest = ((c+P*source[0])//b, source[1:])
            total_in[dest] += 1
            u, first, second = c, [], []
            for d in source:
                first.append((u//B+A*d) % b)
                second.append((u//A+B*d) % b)
                u = (u+P*d)//b
            total_out[tuple(first)] += 1
            total_out[tuple(second)] -= 1
            edges[v, z] = dest
    assert all(total_in[v] == b for v in vertices)
    assert not any(total_out.values())
    return edges


def inverse(A, B, b, k, x):
    """Return x' with D(x') = -D(x) by a complementary Euler circuit."""
    edges = graph(A, B, b, k)
    root = (0, (0,)*(k-1))
    v = root
    removed = Counter()
    for z in digits(x, b)+[0]*(len(digits(A*B, b))+k):
        removed[v, z] += 1
        v = edges[v, z]
    assert v == root
    r = 1 + max(removed.values())
    exits = {}
    for edge in edges:
        v, z = edge
        exits.setdefault(v, []).extend([z]*(r-removed[edge]))
    path = [(root, None)]
    backward = []
    while path:
        v, digit = path[-1]
        if exits[v]:
            z = exits[v].pop()
            path.append((edges[v, z], z))
        else:
            if digit is not None:
                backward.append(digit)
            path.pop()
    assert not any(exits.values())
    y = 0
    for z in backward:
        y = y*b+z
    p = difference(A, B, x, b, k)
    p.update(difference(A, B, y, b, k))
    assert not any(p.values())
    return y


def shortcut(n, word):
    for bit in word:
        assert n % 2 == int(bit)
        n = (3*n+1)//2 if int(bit) else n//2
    return n


def endpoint(n, m, k):
    a, c = bin(n)[2:], bin(m)[2:]
    assert len(a) == len(c)
    assert bounded(a, k) == bounded(c, k)
    assert bounded('L'+a[1:]+'R', k) == bounded('L'+c[1:]+'R', k)


if __name__ == '__main__':
    cases = 0
    for A, B, b, k in ((2, 3, 2, 1), (8, 9, 2, 2), (2, 3, 3, 3),
                         (2, 3, 6, 2), (4, 3, 10, 2)):
        assert gcd(A, B) == gcd(A-B, b-1) == 1
        for x in (0, 1, 17, 31, 150):
            inverse(A, B, b, k, x)
            cases += 1
    print(cases, "complementary Euler circuits verified")

    # A complete binary construction with k=2 and parity word 110.
    # F(8)=F(1), so we can use multipliers 1 and 9 for the corrections.
    n0, m0, U = 27, 31, 1
    assert shortcut(n0, "110") == m0
    # A simple direct solution of (2).
    z0 = 57
    adjusted = difference(8, 9, z0, 2, 2)
    adjusted.update(difference(8, 9, U, 2, 2))
    adjusted.update(padded(n0, 2, 2))
    adjusted.subtract(padded(m0, 2, 2))
    assert not any(adjusted.values())
    for x in (1, 5, 12):
        y = inverse(1, 9, 2, 2, x)
        w = x + (y << (x.bit_length()+8))
        z = (z0 << 10)+(w << 32)+(U << (48+w.bit_length()))
        n, m = n0+8*z, m0+9*z
        assert shortcut(n, "110") == m and n < m and n % 4 == m % 4
        endpoint(n, m, 2)
    print("Three growing binary examples with neutral insertions verified")

    n, m = 2**21 + 2**12 + 127, 2**21 + 2**15 + 127
    assert shortcut(n, "1111111010000111001") == m
    endpoint(n, m, 6)
    print(f"Equal H_6 on the 19-step segment {n} -> {m}")

    # Single-return variant, including the affine change to indices.
    for s, r in ((1, 2), (1, 9), (6, 18), (23, 67), (110, 220)):
        word = "100"*s+"1"*r+"00"
        A = 2**len(word)
        B = 3**word.count("1")
        C = 0
        for j, bit in enumerate(word):
            if bit == '1':
                C = 3*C+2**j
        D, rem = divmod(20*B+C-20*A, 27)
        assert not rem and D % 2
        x = D*pow(A-B, -1, 2*A) % (2*A)+2*A
        y = 27*x+20
        for j, bit in enumerate(word, 1):
            y = shortcut(y, bit)
            assert (y % 27 == 20) == (j == len(word)) and y != 1
        assert A*(y//27) == B*x+D and (y//27-x) % 2 == 0
    print("Five single-return words checked in section and index coordinates")
