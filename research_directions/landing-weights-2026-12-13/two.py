"""Minimize over two section returns by reconstructing large intermediates."""
from collections import Counter
import sys

from least import least_section


def valuation_unit(n, b):
    """Return exponent and unit for n>0."""
    d = 0
    while n % b == 0:
        n //= b
        d += 1
    return d, n


def ceil_power3(n):
    # The integer estimate only initializes a search. The comparisons are exact.
    e = (n.bit_length()-1)*63093//100000
    q = 3**e
    while q < n:
        e, q = e+1, 3*q
    while q//3 >= n:
        e, q = e-1, q//3
    return e, q


def blocks(d, limit):
    """Yield [u,v] and the least distance from d in that interval."""
    for t in range(max(1, d-251), min(limit, d+251)+1):
        yield t, t, abs(t-d)
    for sign, stop in ((1, limit-d), (-1, d-1)):
        m = 252
        while m <= stop:
            k = min(stop, m+m//6)
            yield min(d+sign*m, d+sign*k), max(d+sign*m, d+sign*k), m
            m = k+1


def exact_gap(p, y, t):
    for i in range(t):
        p = (3*p+1)//2 if p % 2 else p//2
        if p == 1 or p % 27 == 20:
            return i+1 == t and p == y
    return False


def least_two(y, stats=None):
    """Return the least source and its intermediate, both in S, for L²(x)=y."""
    if y <= 0 or y % 27 != 20:
        raise ValueError("expected a positive section value")
    if stats is None:
        stats = Counter()
    d, _ = valuation_unit(4*(y//27)+3, 3)
    mid = least_section(y//27)[0]
    best = least_section(mid//27)[0]
    R = (best+1)//6
    limit = d+3*(R.bit_length()-1)+75
    scale = 3**d
    floor = (4*y << d)-48*scale
    for u, v, m in blocks(d, limit):
        stats["blocks"] += 1
        # Q is a guaranteed common ternary divisor for this whole block.
        R = (best+1)//6
        low = max(0, (m+2)//3-25)
        denom = R << d
        exponent, Q = ceil_power3(((floor << (u+low))+denom-1)//denom)
        bound = (48*scale << v) >> d
        if m >= 252:
            assert Q > 2*bound
        Z = 4*y << v
        for K in range((Z+bound) % Q - bound, bound+1, Q):
            stats["residues"] += 1
            if not K:
                continue
            shift = (K & -K).bit_length()-1
            t = v-shift
            if t < u:
                continue
            more, w = valuation_unit(((Z-K)//Q) >> shift, 3)
            H = exponent+more-3  # h+D
            lo = max(low, H-min(t, (t+d+1)//2))
            if w > R:
                continue
            hi = min(H, (R//w).bit_length()-1)
            # 3^D*w must be 3 mod 4.
            if (w % 4 == 1) != (lo % 2 == 1):
                lo += 1
            for D in range(lo, hi+1, 2):
                stats["candidates"] += 1
                if 6*(w << D)-1 >= best:
                    break
                p = (3**(D+3)*w-1)//4
                if not exact_gap(p, y, t):
                    continue
                stats["verified"] += 1
                r = least_section(p//27)[0]
                if r < best:
                    best, mid = r, p
    return best, mid


if __name__ == "__main__":
    for argument in sys.argv[1:]:
        f = int(argument)
        data = Counter()
        x, p = least_two(27*f+20, data)
        print(f, "section path", x, p, 27*f+20, "index path", x//27, p//27, f, dict(data))
