"""Exhaust the comparison tree and verify rules.tsv using integers."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd
from pathlib import Path

from least import RULES, affine, least_index, least_section

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 3**11
UNITS = 2*N//3
EXCEPTIONS = {"00010000", "0"*16}


def step(v):
    return (3*v+1)//2 if v % 2 else v//2


@lru_cache(None)
def rival(h, z):
    """Find a cheap incoming word with at most h odd inversions."""
    d = next(i for i in range(18) if (z << i) % 27 == 20)
    choice = (Q(1 << d), 0, "0"*d)
    if h:
        for j in range(d):
            n = (z << (j+1))-1
            if n % 3 or n % 9 == 0:
                continue
            a, b, v = rival(h-1, (n//3) % (27*3**(h-1)))
            choice = min(choice, (a*Q(1 << (j+1), 3), b-a/3, v+"1"+"0"*j))
    return choice


def check_cut(word, other):
    """Replay on the first admissible x>=47, compare on the whole progression."""
    a, c, q = affine(word)
    x = 20+27*((-(a*20+c)*pow(a*27, -1, q)) % q)
    if x == 20:
        x += 27*q
    v = x
    for digit in word:
        assert v % 2 == int(digit)
        v = step(v)
    for digit in other[::-1]:
        assert v % 27 != 20
        if digit == "0":
            v *= 2
        else:
            assert v % 3 == 2
            v = (2*v-1)//3
    assert v % 27 == 20 and 0 < v < x
    a2, _, q2 = affine(other)
    # Per period x grows by 27*q, the rival by 27*a*q2/a2.
    assert a % a2 == 0 and a*q2 <= a2*q


def classify():
    stack = [""]
    stops, cuts = [], []
    while stack:
        word = stack.pop()
        assert len(word) <= 25
        if word:
            a, c, q = affine(word)
            z = (a*20+c)*pow(q, -1, 27*a) % (27*a)
            if z % 27 == 20:
                stops.append((20, word))
                continue
            scale, offset, other = rival(word.count("1"), z)
            if scale*a < q or (scale*a == q and scale*c+offset*q < 0):
                check_cut(word, other)
                cuts.append(word)
                continue
            if z % 27 == 26:
                stops.append((26, word))
                continue
        stack.extend((word+"0", word+"1"))
    assert len(cuts) == 206 and Counter(z for z, _ in stops) == {20: 65, 26: 68}
    assert sum(1 << (25-len(w)) for w in cuts+[w for z, w in stops]) == 1 << 25
    print("206 prefix comparisons, 65 direct returns, 68 entries to 26")
    return stops


def line(word, factor, shift):
    # Endpoint = (factor*P-1)/shift. Source = (A*P-D)/H.
    a, c, q = affine(word)
    assert q % shift == 0
    return (q//shift)*factor, q//shift+c, a


def congruence(data):
    """Solve x = 20 mod 27, including integrality of x."""
    A, D, H = data
    rhs, modulus = 20*H+D, 27*H
    g = gcd(A, modulus)
    assert rhs % g == 0
    m = modulus//g
    return m, (rhs//g)*pow(A//g, -1, m) % m


def competing_lines(stops):
    for z, word in stops:
        a, c, q = affine(word)
        if z == 20:
            assert word.endswith("01") and a % 3 == 0
            assert (4*(a*20+c)+q) % 81 != 0
            yield 0, line(word, 27, 4)
        elif word in EXCEPTIONS:
            assert a in (1, 3) and q >= 256
            assert (a, c, q) in ((3, 8, 256), (1, 0, 65536))
        else:
            assert a % 3 == 0 and (a*20+c+q) % 81 != 0
            for bit in (0, 1):
                data = (27*(q >> bit), q+c, a)
                if bit == 0:
                    yield 0, data
                yield 1, data


def verify_rules(stops):
    # The kernel-checked list and executable table agree, in order.
    lean = (Path(__file__).resolve().parents[2]/"lean/Collatz/MinimumRules.lean").read_text()
    digits = Path(__file__).with_name("rules.tsv").read_text().splitlines()[1:]
    rows = ["⟨["+",".join(w)+"],"+",".join(fields)+"⟩" for w, *fields
            in (row.split() for row in digits)]
    assert ",\n  ".join(rows) in lean
    winner = {}
    lines = []
    for i, (word, bit, m, r) in enumerate(RULES):
        assert set(word) <= {"0", "1"} and bit in (0, 1)
        # The given source has this prefix. Its residues forbid interior stops.
        v = 20
        for digit in word:
            v = ((3*v+1) if digit == "1" else v)*14 % 27
            assert v != 20
        data = line(word, 3**(3-bit), 1)
        assert congruence(data) == (m, r) and N % m == 0 and r % 3
        A, D, H = data
        assert 4*D > H and 3*A <= 512*H
        assert A >= 6*H and 2*A-D >= 11*H
        lines.append(data)
        for s in range(r, N, m):
            winner.setdefault(s, i)
    assert len(winner) == UNITS and len(set(winner.values())) == len(RULES) == 48
    assert sum(b for _, b, _, _ in RULES) == 37
    for mode, data in competing_lines(stops):
        m, r = congruence(data)
        assert N % m == 0
        A, D, H = data
        for s in range(r, N, m):
            if s % 3 == 0:
                continue
            a, d, h = lines[winner[s]]
            p = s if s >= (2 if mode else 7) else s+N
            assert a*H <= A*h and (a*p-d)*H <= (A*p-D)*h
    print("48 rules checked against every remaining branch on", len(winner), "unit residues")
    return winner, lines


def statistics(winner, lines):
    counts = Counter(winner.values())
    total, rising, targets = Q(0), Q(0), Q(0)
    for i, (word, b, m, r) in enumerate(RULES):
        A, D, H = lines[i]
        a, loss = Q(A, H), Q(D, H)
        dens = Q(27*counts[i], 2*N*a)
        d = 0
        while (slope := Q(27, 4)*Q(3, 2)**d) < a:
            high = (loss-Q(1, 4))/(a-slope)
            # No admissible P in the finite region where constants can matter.
            assert high < r or high < 2**d
            d += 1
        total += dens
        rising += dens/2**d
        targets += Q(counts[i], UNITS*3**d)
    assert targets == Q(9334988, 43046721)
    print("Densities: all least sources", total, "rising least sources", rising,
          "targets with a smaller predecessor", targets)
    assert max(len(w)+2 for w, *_ in RULES) == 22
    assert max(w.count("0")+2-b for w, b, *_ in RULES) == 11
    for p in (129170, 129170+8*3**10):
        assert p % 8 == 2
        f = (3*(p//2)-3)//4
        x, word = least_section(f)
        assert (4*f+3)*2 == 3*p
        print("P", p, "f", f, "least index", x//27, "word", word)
    assert winner[129170] != winner[(129170+8*3**10) % N]


def samples():
    # Every source through this cutoff directly bounds the formula from above.
    for k in range(50001):
        v = step(27*k+20)
        while v != 1 and v % 27 != 20:
            v = step(v)
        if v != 1:
            assert least_section(v//27)[0] <= 27*k+20
    for f in list(range(5001))+[(3**(2*j+1)-3)//4 for j in (10, 100, 500)]:
        v, word = least_section(f)
        assert v % 27 == 20 and least_index(f) == (v//27 if f else 0)
        for i, bit in enumerate(word):
            assert v > 1 and (i == 0 or v % 27 != 20) and v % 2 == int(bit)
            v = step(v)
        assert v == 27*f+20
    print("Forward samples passed, including d=1001")


if __name__ == "__main__":
    statistics(*verify_rules(classify()))
    samples()
