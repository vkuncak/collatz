"""Check the identities of JOINT.md on finite paths. No asymptotic test."""

from fractions import Fraction as Q
from math import prod
from check_transitions import affine, segment, valuation


def smooth(w):
    return 2**valuation(w, 2)*3**valuation(w, 3)


def marks(values, bits, runs):
    """Include every optional isolated position and every empty 26 run."""
    result = list(runs)
    for i, v in enumerate(values):
        if v % 27 == 20 and not any(a <= i <= b and c == 7 for a, b, c in runs):
            result.append((i, i, 7))
        if v % 27 == 26 and values[i-1] % 27 != 26 and v % 2 == 0:
            result.append((i, i, 1))
    return sorted(result)


def identities(values, bits, selected):
    if not selected:
        return
    base = selected[0][1]
    Z, u, C = [], [], []
    for i, (a, b, c) in enumerate(selected):
        w = values[a]+c
        v, rem = divmod(w, 2**(b-a))
        assert rem == 0 and values[b]+c == 3**sum(bits[a:b])*v
        u.append(v)
        z = 2**(b-base)*v*3**sum(bits[a:selected[-1][0]])
        if i:
            p, r, d = selected[i-1]
            assert r < a and valuation(u[i-1], 2) <= 2
            t = a-r
            h, B = affine(bits[r:a])
            offset = B + 2**t*c - 3**h*d
            assert offset != 0
            C.append(offset)
            assert 2**t*w == 3**sum(bits[p:a])*u[i-1] + offset
            assert valuation(z, 2)-valuation(Z[-1], 2) >= t+valuation(w, 2)-2
            assert valuation(offset, 3) >= min(valuation(w, 3),
                                              sum(bits[p:a])+valuation(u[i-1], 3))
        Z.append(z)
    real = Z[0]*prod(abs(z2-z1) for z1, z2 in zip(Z, Z[1:]))
    local_product = Q(real, prod(map(smooth, Z)))
    expected = Q(u[0]*prod(map(abs, C)), 2**(selected[-1][1]-base)*prod(map(smooth, u)))
    assert local_product == expected


def transfer():
    """Test both alignments of a guarded entry with its actual 101 block."""
    for a in (1, 2, 10, 30):
        for b in (0, 1, 10, 30):
            for u in (1, 2, 5, 7, 20):
                w = 8**a*3**b*u
                J = 1536*w-45
                values, bits, runs, _ = segment(J, 1+a)
                Y = 3**5*w-7
                assert values[9] == Y
                assert values[-1] == 3**(5+2*a+b)*u-7
                assert runs[-1] == (9, 9+3*a, 7)
                for e in (0, 1):
                    y = (Y+7)*8**e//9**e-7
                    actual, _, blocks, _ = segment(y//27, a+e)
                    assert actual[3*e] == Y and blocks == [(0, 3*(a+e), 7)]
                    assert smooth(J+45)*3**(4-2*e) == smooth(y+7)*2**(9-3*e)


if __name__ == '__main__':
    total = empty = optional = 0
    for k in range(10000):
        values, bits, runs, events = segment(k, 10)
        all_marks = marks(values, bits, runs)
        with_empty = sum(a < b or c == 1 for a, b, c in all_marks)
        assert with_empty == events
        total += len(all_marks)
        empty += events-len(runs)
        optional += len(all_marks)-events
        identities(values, bits, all_marks)
        if len(all_marks) >= 3:
            identities(values, bits, all_marks[::2])
    assert empty and optional
    print(f"10,000 starts with {total} marks, including {empty} empty 26 runs and {optional} optional marks")
    transfer()
    print("80 guarded inputs checked in both alignments")
