"""Exact tests of a priority rule for counting each endpoint once."""
from fractions import Fraction


def column_words(t):
    """In each column use the least source X, endpoint Y and rise count h."""
    layer = [(0, 0, 0)]
    for n in range(t+1):
        yield n, layer
        if n == t:
            break
        next_layer = []
        for x, y, h in layer:
            for j in range(2):
                z = y + j*3**h
                bit = z % 2
                next_layer.append((x+j*2**n, (3*z+1)//2 if bit else z//2, h+bit))
        layer = next_layer


def records(N, t, verify=True):
    """Visit lower rise counts first. Compare exact and homogeneous caps."""
    # All heights are scaled by 2^t. Key at fixed h by residue and sort by
    # length and C. C=2^n*y-3^h*x makes equal-count ties stable on extension.
    levels = [[] for _ in range(t+1)]
    for n, layer in column_words(t):
        for x, y, h in layer:
            c = 2**n*y-3**h*x
            assert 0 <= c and (c+2**n)*2**h <= 2**n*3**h
            levels[h].append((n, c, x, y))
    upper = {}
    seen = set()
    square = model = 0
    for h, level in enumerate(levels):
        stride = 3**h
        for n, c, x, y in sorted(level):
            prev = exact = 0
            for j in range(h+1):
                slope, cap = upper.get((j, y % 3**j), (0, 0))
                prev, exact = max(prev, slope), max(exact, cap)
            slope = stride * 2**(t-n)
            cap = slope*N + c*2**(t-n)
            upper[h, y] = max(prev, slope), max(exact, cap)
            # Increment of the third power of the maximum slope at a root,
            # averaged over the 3^t roots. Keep integer factors until the end.
            model += max(slope**3 - prev**3, 0) * 3**(t-h)
            for j in range(0, (N-x+2**n-1)//2**n):
                dest = y + stride*j
                if verify:
                    assert (dest*2**t < exact) == (dest in seen)
                if dest*2**t >= exact:
                    square += dest**2
                    if verify:
                        seen.add(dest)
    if verify:
        direct = set()
        for x in range(N):
            for _ in range(t+1):
                direct.add(x)
                x = x//2 if x % 2 == 0 else (3*x+1)//2
        assert seen == direct and square == sum(y*y for y in direct)
    return (Fraction(square*8**t, N**3*10**t),
            Fraction(model, 3*3**t*10**t))


def hash_test():
    """Exact average collision check with added noise for powers of two."""
    for L in range(1, 8):
        m = 2**L
        rotations = {s*pow(3, h, m) % m for h in range(m) for s in (1, -1)}
        assert rotations == set(range(1, m, 2))
        for b in range(1, L+1):
            D = 2**(L-b)
            for delta in range(1, m):
                hits = sum(max(D - min(a*delta % m, -a*delta % m), 0)
                           for a in rotations)
                assert hits*m == (D**2*len(rotations) if delta % D else 0)


if __name__ == "__main__":
    hash_test()
    print("signed powers and all nonzero differences, L=1..7: ok")
    for t in range(9):
        for n in range(1, 2**t+3):
            records(n, t)
    print("priority compared to direct iteration, t=0..8, N=1..2^t+2: ok")
    print("t, actual squares/10^t, normalized profile prediction")
    for t in range(1, 17):
        actual, prediction = records(2**t, t)
        print(t, f"{float(actual):.8f}", f"{float(prediction):.8f}")
