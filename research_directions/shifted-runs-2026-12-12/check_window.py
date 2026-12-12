"""Finite audits for WINDOW.md. The asymptotic theorem is not a numerical test."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def parse(word, length):
    """Greedy prefixes with a forced last repeated factor. Use left-to-right copies."""
    n = len(word)
    first, match = {}, {}
    assert 1 <= length <= n
    for i in range(n - length + 1):
        factor = word[i:i+length]
        if factor in first:
            match[i] = first[factor]
        else:
            first[factor] = i
    p = len(first)
    if not match:
        assert p == n - length + 1
        return False, False
    j = max(match)
    r = n - (j + length)
    out = []
    singles = copies = 0
    overlap = False
    while len(out) <= j:
        i = len(out)
        if i not in match:
            out.append(word[i])
            singles += 1
            continue
        count = length if i == j else min(length, j-i)
        source = match[i]
        assert source < i
        copies += 1
        overlap |= i-source < count
        for k in range(count):
            out.append(out[source+k])
    assert tuple(out) == word[:n-r]
    assert singles <= p-r and copies <= 2 + j//length
    return True, overlap


def parity(x):
    assert x.denominator % 2
    return x.numerator & 1


def advance(x):
    return ((3*x+1) if parity(x) else x)/2


def affine(word):
    c = h = 0
    for i, bit in enumerate(word):
        if bit:
            c = 3*c + (1 << i)
            h += 1
    assert 0 <= c <= 3**len(word) - (1 << len(word))
    return h, c


def verify_orbit(x, n):
    y, multiplier, correction, total = x, Q(1), Q(1), Q(0)
    bits, slopes = [], [multiplier]
    for i in range(n):
        bit = parity(y)
        bits.append(bit)
        total += bit*multiplier/3
        if bit:
            correction *= 1 + 1/(3*y)
        multiplier *= Q(2, 1+2*bit)
        slopes.append(multiplier)
        y = advance(y)
        assert multiplier*y == x + total == x*correction
        assert (multiplier*y*x.denominator/(1 << (i+1))).denominator % 2
    for i in range(n):
        for t in range(1, min(7, n-i)+1):
            base = bits[i:i+t]
            h, c = affine(base)
            q = 1
            while bits[i+q*t:i+(q+1)*t] == base:
                q += 1
            end = i + t*q
            val = sum((slopes[j] for j in range(i, end) if bits[j]), Q(0))/3
            assert val == Q(c, 3**h - (1 << t))*(slopes[i]-slopes[end])
            assert slopes[i]*Q(c, 3**h) == sum(
                (slopes[j] for j in range(i, i+t) if bits[j]), Q(0))/3


def distinct(bits, length):
    """Exact doubling of substring identifiers. No hash approximation."""
    ids = bits
    width = 1
    while width < length:
        shift = min(width, length-width)
        table = {}
        ids = [table.setdefault(pair, len(table)) for pair in zip(ids, ids[shift:])]
        width += shift
        if len(ids) == len(table):
            return len(bits) - length + 1
    return len(set(ids))


def residual(r):
    length = 2*3**r+1
    source = (1 << length) - 1
    x = 3**length - 1
    for bit in ("010001" if r%2 else "010010"):
        assert x % 2 == int(bit)
        x = (3*x+1 if x%2 else x)//2
    assert 64*x == 3**(length+2) + (29 if r%2 else 13)
    bits, drop = [], None
    for t in range(1, 4*length+1):
        bits.append(x & 1)
        x = (3*x+1 if x%2 else x)//2
        if x < source and drop is None:
            drop = t
    p = distinct(bits, length)
    print(r, length, p, 3*length+1, "yes" if 2*p <= 5*length else "no", drop)


def main():
    trials = repeats = overlaps = 0
    for n in range(1, 11):
        for word in product((0, 1), repeat=n):
            for length in range(1, n+1):
                hit, overlap = parse(word, length)
                assert distinct(word, length) == len(
                    {word[i:i+length] for i in range(n-length+1)})
                trials += 1
                repeats += hit
                overlaps += overlap
    print("Word/length pairs, repeated, overlapping copies:", trials, repeats, overlaps)
    for a in (-229, -19, -1, 1, 19, 229):
        for d in (1, 3, 5, 17):
            verify_orbit(Q(a, d), 64)
    print("Checked multiplier, offset and power identities on 24 signed rational starts.")
    print("r L p_L maximum passes_5L/2 first_drop_from_H_within_4L")
    for r in range(1, 10):
        residual(r)


if __name__ == "__main__":
    main()
