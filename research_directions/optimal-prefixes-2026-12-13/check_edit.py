"""Exact checks for EDIT.md. No external dependencies."""
from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")



def walk(x, length):
    bits = ""
    for _ in range(length):
        bit = x % 2
        bits += str(bit)
        x = (3 * x + 1) // 2 if bit else x // 2
    return bits, x


def classification(limit=4096, max_length=10):
    tests = hits = 0
    for length in range(max_length + 1):
        arms = {}
        for b in range(1, limit + 1):
            word, z = walk(b, length + 2)
            if word.endswith("01"):
                arms[word[:-2], z] = b
        for a_in in range(1, limit + 1):
            word, z = walk(a_in, length + 2)
            if not word.endswith("00"):
                continue
            tests += 1
            u = word[:-2]
            h = u.count("1")
            d, rem = divmod(4 * z + 1, 3 ** (h + 1))
            # Any rival satisfies b < a_in by strict monotonicity on U.
            b = arms.get((u, z))
            assert (rem == 0) == (b is not None)
            if rem:
                continue
            hits += 1
            assert 3**h * d % 4 == 3
            a = 3 * 2**length * d - a_in
            assert 1 <= a <= 2 ** (length - h)
            assert walk(-a, length) == (u, -1)
            assert b == 2**length * d - a
            assert 3 * (b + 1) <= a_in + 1 <= 5 * (b + 1)
    print(f"{tests} U00 paths, {hits} tail pairs")


def section(limit=4096, max_length=10):
    tests = hits = 0
    for length in range(max_length + 1):
        arms = {}
        for m in range(1, limit + 1):
            word, z = walk(9 * m - 1, length + 2)
            if word.endswith("01"):
                arms[word[:-2], z] = m
        for n in range(4, limit + 1, 4):
            word, z = walk(9 * n - 1, length + 4)
            assert word.startswith("11")
            if not word.endswith("00"):
                continue
            tests += 1
            u = word[2:-2]
            h = u.count("1")
            d, rem = divmod(4 * z + 1, 3 ** (h + 1))
            m = arms.get((u, z))
            assert (rem == 0 and d % 9 == 0) == (m is not None)
            if m is None:
                continue
            hits += 1
            a = 3 * 2**length * d - (81 * n // 4 - 1)
            assert a % 27 == 1 and 27 * (3 * n // 4 - m) == 2 * (a - 1)
            assert m < n
    print(f"{tests} 11U00 paths, {hits} section pairs")
    for n, m, u, z in [(52, 39, "", 263), (1348, 985, "0000010000", 20)]:
        assert walk(9 * n - 1, len(u) + 4) == ("11" + u + "00", z)
        assert walk(9 * m - 1, len(u) + 2) == (u + "01", z)


def constants():
    weights = (0, 67, 25, 0, 35, 48, 0, 69, 49)
    for v in range(1, 28):
        total = weights[2 * v % 9]
        if v % 3 == 1:
            total += weights[((2 * v + 1) // 3) % 9]
        assert 100 * total <= 141 * weights[v % 9]
    assert 3**61 * 25**100 < 49**100
    assert 5**100 * 2**61 * 25**100 < 2**100 * 3**61 * 49**100
    print("27 signed branching inequalities and both correction bases checked")


def signed_bound():
    # e^(.7)>2, hence log(2)<.7.
    z = Q(7, 10)
    assert 1 + z + z*z/2 + z**3/6 > 2
    assert Q(1, 14) + Q(1, 20) + (1 + 30*z)/9 < Q(8, 3)
    area = Q(0)
    for k in range(31, 401):
        j = 61 * k // 100 - 2
        numerator = k + 3**j + sum(comb(k-1, i) for i in range(j, k))
        area += Q(numerator, 2**k)
    assert area < Q(15, 2)
    rho = Q(49, 50)
    assert 3 * rho**401 / (1-rho) < Q(1, 20)
    assert Q(8, 3) + Q(5, 14)*(Q(15, 2) + Q(1, 20)) < 6
    # a < 729*(81/4)/(4 - 729/n).
    assert 729 * Q(81, 4) / (4 - Q(729, 4096)) < 4096
    # 49153/32768 < 2^(317/200)/2.
    assert 49153**200 < 16384**200 * 2**317
    print("Signed correction and physical floor constants checked")


def signed_starts():
    survivors = []
    units = hits = longest = 0
    for a in range(1, 4096):
        if a % 3 == 0:
            continue
        units += 1
        y = a
        seen = set()
        length = odds = 0
        while y != 1 and y not in seen:
            seen.add(y)
            length += 1
            odds += y % 2
            y = (3*y-1)//2 if y % 2 else y//2
            assert length <= 118
        longest = max(longest, length)
        if y == 1:
            hits += 1
            if 200 * length - 317 * odds <= 468:
                survivors.append((a, length, odds))
    assert (units, hits, longest) == (2730, 891, 118)
    assert survivors == [(1, 0, 0), (2, 1, 0), (4, 2, 0)]
    print(f"{units} units, {hits} hit 1, {longest} steps at most, {survivors}")


def heads():
    examples = {
        ("11", 0): (4160, 3120),
        ("0111", 0): (4295, 2416),
        ("110011", 0): (7092, 2992),
        ("11101010", 1): (15496, 4903),
    }
    found = set()
    assert 551//83 == 6
    for r in range(1, 7):
        for bits in product("01", repeat=2*r):
            w = "".join(bits)
            if w.count("1") != r+1:
                continue
            if any(200*(i+2) > 317*(w[:i].count("1")+2) for i in range(1, 2*r+1)):
                continue
            a_in = -1
            for bit in w:
                a_in = 14*(3*a_in+1 if bit == "1" else a_in) % 27
            if 83*r + 200 <= 551:
                assert (a_in+2) % 27 != 0  # Empty common block
            for j in range(3):
                if 83*r + 200*j <= 551 and (a_in+3-2**(j+1)) % 27 == 0:
                    found.add((w, j))
    assert found == set(examples)
    for (w, j), (n, m) in examples.items():
        u = "0"*j + "1"*4
        original = w + u + "00"
        other = u + "01"
        assert len(original) > len(other)
        assert 2*original.count("1") - len(original) == 2*other.count("1") - len(other)
        p = 4*n-1
        assert p >= 16384 and walk(p, 2) == ("11", 9*n-1)
        x = 9*n-1
        assert all(walk(x, i)[1] >= p for i in range(len(original)+1))
        word, z = walk(x, len(original))
        assert word == original
        assert 0 < m < n and walk(9*m-1, len(other)) == (other, z)
    print(f"Under the physical floor exactly these heads remain: {sorted(found)}")


if __name__ == "__main__":
    constants()
    classification()
    section()
    signed_bound()
    signed_starts()
    heads()
