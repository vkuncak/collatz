#!/usr/bin/env python3
"""Late smaller sources. Count the filters on all words, audit small starts."""
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")


def check_ratios():
    for j in range(65):
        for o in range(j+1):
            for a, b in ((1, 1), (1, 2), (2, 3), (8, 9), (4, 9)):
                if a*3**o < b*2**j:
                    assert a*49153**o < b*16384**o * 2**j


def counts(modulus):
    # z is the orbit value mod 9 once o>=2. For o=1 it is valid mod 3.
    # p=1 means active odd run, p=2 means one following halving.
    row = Counter({(0, 0, 0): 1})
    result = [1]
    for j in range(1, 65):
        new = Counter()
        for (o, z, p), ways in row.items():
            for bit in (0, 1):
                if bit:
                    phase = int(p == 1 or 3**o < 2**j)
                elif p == 2:
                    continue
                else:
                    phase = 2 if p == 1 else 0
                t = o + bit
                s, d = 3**t, 2**j
                if s < d:
                    continue
                w = (5*((1+2*bit)*z+bit))%9
                if modulus >= 3 and t and w%3 == 2 and 2*s < 3*d:
                    continue
                if modulus >= 9 and t >= 2:
                    if (w == 4 and 8*s < 9*d) or (w == 8 and 4*s < 9*d):
                        continue
                new[t, w, phase] += ways
        row = new
        result.append(sum(row.values()))
    return result


def direct(x, modulus):
    y, o, active, since = x, 0, False, 0
    for j in range(1, 65):
        if y%2:
            active = (active and since == 0) or (y-1)//2 < x
            since = 0
            o += 1
            y = (3*y+1)//2
        else:
            since += 1
            y //= 2
            if active and since == 2:
                return j
        if y < x:
            return j
        if modulus >= 3 and o and y%3 == 2 and (2*y-1)//3 < x:
            return j
        if modulus >= 9 and o >= 2:
            if y%9 == 4 and (8*y-5)//9 < x:
                return j
            if y%9 == 8 and (4*y-5)//9 < x:
                return j
    return 65


def check_small(modulus, result):
    # Check each guard on the actual small inputs. A failed earlier
    # guard already removes the start in both descriptions.
    hist = Counter()
    for x in range(2, 2**16+1):
        stop = direct(x, modulus)
        hist[stop] += 1
        if x < 16384:
            y, o = x, 0
            for j in range(1, min(64, stop)+1):
                if y%2:
                    assert (y < 2*x) == (3**o < 2**j)
                    o += 1
                    y = (3*y+1)//2
                else:
                    y //= 2
                assert (y < x) == (3**o < 2**j)
                if modulus >= 3 and o and y%3 == 2:
                    assert (2*y < 3*x) == (2*3**o < 3*2**j)
                if modulus >= 9 and o >= 2 and y%9 in (4, 8):
                    a = 8 if y%9 == 4 else 4
                    assert (a*y < 9*x) == (a*3**o < 9*2**j)
    for j in range(2, 17):
        assert sum(n for t, n in hist.items() if t > j) == result[j]*2**(16-j)


if __name__ == "__main__":
    check_ratios()
    for modulus in (1, 3, 9):
        result = counts(modulus)
        check_small(modulus, result)
        print("modulus", modulus, "depth and survivors before initial mod 9")
        for j in (16, 20, 22, 24, 32, 34, 48, 64):
            print(j, result[j])
