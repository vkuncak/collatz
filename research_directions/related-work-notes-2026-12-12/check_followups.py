"""Exact finite checks for notes 6–9. Run without Python's -O option."""
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O to enable the checks")


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def valuation(x):
    n = 3*x+1
    return (n & -n).bit_length()-1


def odd_step(x):
    return (3*x+1) >> valuation(x)


def realize(word):
    """Complete at 1 while prescribing the initial residue 20 modulo 27."""
    A = B = 0
    for a in word:
        B, A = 3*B + 2**A, A+a
    t = len(word)
    m = 3**(t+4)
    goal = (1+3*(B+3**t*20)*pow(2, -A, m)) % m
    k, period = 0, 1
    for _ in range(t+3):
        k, = [j for j in (k, k+period, k+2*period)
              if pow(4, j, 9*period) == goal % (9*period)]
        period *= 3
    if k < 50:
        k += period
    x, rem = divmod((2**A)*((4**k-1)//3)-B, 3**t)
    assert rem == 0 and x > 2**71 and x % 27 == 20
    labels = []
    for a in word + (2*k,):
        assert x > 1 and x % 2 and valuation(x) == a
        if x % 32 in (9, 25):
            assert x % 27 == 20
            u, v = shortcut(x), shortcut(shortcut(x))
            assert (u % 27, v % 27, shortcut(v) % 27) == (17, 22, 20)
            assert shortcut(v)//27 == (9*(x//27)+1)//8
            labels.append(x % 32)
        x = odd_step(x)
    assert x == 1
    return tuple(labels)


def chang():
    x = (8*4**44-29)//27
    assert x > 2**71 and x % 32 == 25
    for a in (2, 1, 88):
        assert valuation(x) == a
        x = odd_step(x)
    assert x == 1
    for length in range(1, 6):
        for labels in product((9, 25), repeat=length):
            word = sum(((2, 1) if c == 25 else (2, 1, 1, 1, 3) for c in labels), ())
            # Avoid expanding integers with exponentially many digits.
            if len(word) <= 11:
                assert realize(word) == labels
    for K in range(5, 20):
        counts = [0]*8
        for n in range(1, 2**K, 4):
            counts[odd_step(n) % 8] += 1
        assert counts[3]+counts[7] == 2**(K-3)-1
        assert counts[3]-counts[7] == (-1)**(K+1)
    path = [27]
    while path[-1] != 1:
        path.append(odd_step(path[-1]))
    ends = [u for u, v in zip(path, path[1:]) if u % 4 == 1 and v % 4 == 3]
    assert len(path) == 42 and sum(u % 4 == 1 for u in path[:-1]) == 17
    assert ends == [41, 121, 137, 233, 445, 377, 425, 2429, 61]
    for x in range(1, 1024, 2):
        a = valuation(x)
        assert min(a, 3) == 1+(x % 4 == 1)+(x % 8 == 5)
        bits = [1]
        for _ in range(a):
            x = shortcut(x)
            bits.append(x % 2)
        sample = [bits[j] for j in range(1, a+1) if any(bits[max(j-2, 0):j])]
        assert (len(sample), sample.count(0)) == (1+(a >= 2), (a >= 2)+(a >= 3))
    print("Chang: complete trajectories, balance sign and selected parities checked")


def rotation():
    assert 5*259+1 == 6**3*(5*1+1)
    for start, steps in [(259, 122), (459759, 213)]:
        x, evens = start, 0
        for _ in range(steps):
            assert x != 1
            y = 3*x+1 if x % 2 else x//2
            assert (5*y+1)*(1 if x % 2 else 6) == 3*(5*x+2)
            evens += x % 2 == 0
            x = y
        assert x == 1 and (start != 459759 or evens == 138)
    for x in range(1, 65537):
        assert 2*(4*shortcut(x)+1) == 3**(x % 2)*(4*x+2)
    assert 3**3*100**5 < (2*97)**5
    assert 5**5*2**3*1000**5 < (4*985)**5*3**3
    print("Rotation: both affine identities, hitting times and geometric bounds checked")


def liu():
    residues = (1, 2, 4, 5, 7, 8)
    digits = {r: [v for v in range(1, 7) if r*2**v % 9 in (4, 7)] for r in residues}
    assert list(digits.values()) == [[2,4], [1,3], [2,6], [3,5], [4,6], [1,5]]
    assert [odd_step(x) for x in [85, 341]] == [1, 1]
    for t in range(9):
        seen = set()
        for sums in combinations(range(1, 2*t+1), t):
            x, prev = 5, 0
            for s in sums:
                rank, prev = s-prev, s
                v = digits[x % 9][(rank-1) % 2] + 6*((rank-1)//2)
                y = (x*2**v-1)//3
                assert v <= 3*rank+1 and odd_step(y) == x and y > 1
                x = y
            assert x*3**t <= 5*128**t
            seen.add(x)
        assert len(seen) == comb(2*t, t)
    for p, q, weights, bounds, minima in [
        (1, 2, [4,6,3,3,2,4], [1224,866,612,433,306,216], [330,120,246,60,162,590]),
        (3, 5, [9,14,6,6,4,10], [1275,841,555,366,241,159,105,69,45,30,19,13],
         [289,85,742,113,38,222])]:
        w = dict(zip(residues, weights))
        slack = {}
        for z in range(1, 27):
            if z % 3:
                total = 0
                for v, d in enumerate(bounds, 1):
                    assert d**q * 2**(p*v) < 1000**q * 3**p
                    if z*2**v % 9 in (4, 7):
                        total += d*w[((z*2**v-1)//3) % 9]
                slack[z] = total-1000*w[z % 9]
        assert [min(slack[z] for z in range(r, 27, 9)) for r in residues] == minima
    for y in range(20, 100000, 27):
        seeds = (4*y, 2*(2*y-1)//3)
        assert all(b % 3 == 2 and shortcut(shortcut(b)) == y for b in seeds)
        assert shortcut(seeds[0]) % 2 != shortcut(seeds[1]) % 2
    print("Liu: ranks through t=8, both weight certificates and section seeds checked")


def remaining(j, r=1, y=2, power=3, length=1):
    """Lift eligible odd prefixes, with y=T^length(r) and power=3^odd_count."""
    if length == j:
        yield r+(1 << j)
        return
    step = 1 << length
    for x, image in ((r, y), (r+step, y+power)):
        factor = power * (3 if image % 2 else 1)
        if factor >= step:
            yield from remaining(j, x, shortcut(image), factor, length+1)


def ramzy():
    for a in range(2, 128):
        u = (3**a).bit_length()
        assert 2**a*(2**u-3**a) > 3**a
    gamma = [1,2,6,17,34,77,177,354,751,1502,3117,6565,13130,26958,55882,111764,
             227600,455200,921833,1878800,3757600,7593367,15415312]
    delta = [0,0,0,0,1,1,1,8,9,43,53,64,261,337,426,1580,2109,6949,9705,13242,42398,60109,83390]
    rows = [[], [0, 1]]
    for n in range(2, 26):
        M = 2**n
        prev = [0]+rows[-1]+[0]
        rows.append([prev[a]+prev[a+1] if 3**a >= M//2 else 0 for a in range(n+1)])
        if n < 3:
            continue
        bound = sum(value for k in range(1, n//2)
                    for a, value in enumerate(rows[n-2*k-1]) if 3**(a+(k>1)) > M//2)
        assert M//2-sum(rows[n]) == gamma[n-3] and bound == delta[n-3]
    for n, expected in [(3,1), (6,3), (10,38), (14,413), (20,24806), (25,379018)]:
        M, count, hits = 2**n, 0, 0
        for x in remaining(n):
            count += 1
            for _ in range(n):
                x = shortcut(x)
                if x <= M:
                    hits += 1
                    break
        assert count == sum(rows[n]) and hits == expected
    print("Ramzy: gamma, delta through n=25 and six supplemental counts checked")


if __name__ == "__main__":
    chang()
    rotation()
    liu()
    ramzy()
