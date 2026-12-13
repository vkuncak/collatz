"""Integer checks for TRANSITIONS.md. No asymptotic claim is tested here."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def valuation(x, p):
    assert x != 0
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def affine(word):
    """Return b,B in the shortcut word map (3**b * x + B) / 2**len(word)."""
    b = B = 0
    for i, bit in enumerate(word):
        if bit:
            b += 1
            B = 3*B + 2**i
    return b, B


def segment(k, returns):
    """Decompose a real segment into selected stretches and bridges."""
    values = [27*k + 20]
    bits = []
    runs = []
    events = 0
    while returns:
        start = len(bits)
        loop = None
        while True:
            x = values[-1]
            if x % 27 == 26 and loop is None:
                loop = len(bits)
            b = x % 2
            bits.append(b)
            values.append((3**b*x + b)//2)
            if values[-1] == 1:
                return values[:start+1], bits[:start], runs, events
            if values[-1] % 27 == 20:
                break
        returns -= 1
        word = bits[start:]
        if word == [1, 0, 1]:
            if runs and runs[-1][1:] == (start, 7):
                runs[-1] = (runs[-1][0], len(bits), 7)
            else:
                runs.append((start, len(bits), 7))
                events += 1
        elif loop is not None:
            events += 1
            assert bits[-2] == 0 and loop <= len(bits) - 2
            assert all(bits[loop:-2])
            if loop < len(bits) - 2:
                runs.append((loop, len(bits) - 2, 1))
        else:
            assert word[-2:] == [0, 1]
            e = word[:-2].count(0)
            assert e >= 1 and len(word) <= 2*e + 3
            n = len(word)
            b, B = affine(word)
            assert 32 * 3**b <= 27 * 2**n and B <= 20 * 2**n
            assert (values[-1]+1)*200**n <= (values[start]+1)*199**n
    return values, bits, runs, events


def arithmetic(values, bits, runs):
    """Check the shifted recurrences and the product of local norms."""
    sizes, odds, u = [], [], []
    for a, b, c in runs:
        n, h = b-a, sum(bits[a:b])
        t, rem = divmod(values[a]+c, 2**n)
        assert rem == 0 and values[b]+c == 3**h*t
        sizes.append(n)
        odds.append(h)
        u.append(t)
    if len(runs) < 2:
        return

    l, exps, offsets = [0], [], []
    for i in range(len(runs)-1):
        _, a, c = runs[i]
        b, _, d = runs[i+1]
        t = b - a
        h, B = affine(bits[a:b])
        C = B + 2**t*d - 3**h*c
        assert C != 0 and valuation(u[i], 2) <= 2
        assert u[i+1] * 2**(t + sizes[i+1]) == 3**(h + odds[i])*u[i] + C
        l.append(l[-1] + t + sizes[i+1])
        exps.append(h + odds[i])
        offsets.append(C)

    Z = [2**a * v * 3**sum(exps[i:]) for i, (a, v) in enumerate(zip(l, u))]
    product = Q(Z[0], 3**valuation(Z[0], 3) * 2**valuation(Z[-1], 2))
    bound = Q(u[0], 2**l[-1])
    for i, C in enumerate(offsets):
        diff = Z[i+1]-Z[i]
        assert diff == 2**l[i]*C*3**sum(exps[i+1:])
        assert valuation(Z[i+1], 2) - valuation(Z[i], 2) >= sizes[i+1]-2
        product *= Q(abs(diff), 3**valuation(diff, 3) * 2**valuation(diff, 2))
        bound *= abs(C)
    assert 0 < product <= bound


if __name__ == '__main__':
    theta = Q(199, 200)
    assert Q(15, 16) + Q(3, 4*21) == Q(109, 112) <= theta**5
    assert Q(5, 4)*Q(5, 6)**2 <= theta**7 and Q(5, 6) <= theta**2

    total = mixed = 0
    for k in range(1, 20001):
        values, bits, runs, events = segment(k, 10)
        assert len(runs) <= events and len(values) == len(bits)+1
        arithmetic(values, bits, runs)
        if len(runs) >= 3:
            arithmetic(values, bits, runs[::2])
        total += len(runs)
        mixed += len({c for _, _, c in runs}) == 2
    assert total > 0 and mixed > 0
    print("20,000 starts through ten returns or termination")
    print(f"{total} selected stretches, {mixed} segments with both shifts")

    for a in (1, 2, 5, 20, 100, 200):
        for u in (1, 3, 7, 12):
            values, bits, runs, _ = segment(8**a*u-1, a+5)
            assert values[3*a] == 27 * 9**a * u - 7
            assert runs[0] == (0, 3*a, 7)
            arithmetic(values, bits, runs)
    print("24 prescribed 101 blocks through length 200 passed")
