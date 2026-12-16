"""The exact count of surviving continuations as a function of prefix reserve.

Run with python3 -I -S stairs.py.  Integer comparisons and Fraction keys
keep the thresholds exact. The least significant bit is read first.
"""

from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import product


def width(r):
    """Distinct counts over all surviving prefixes with r more bits."""
    return 1 + sum(cutoff_steps(r))


def cutoff_steps(r):
    h, p = 0, 1
    for i in range(1, r+1):
        if p < 1 << i:
            h += 1
            p *= 3
        yield h


@lru_cache(None)
def number(r, d, h):
    if 3**h < 1 << d:
        return 0
    if 3**h >= 1 << (d+r):
        return 1 << r
    return number(r-1, d+1, h) + number(r-1, d+1, h+1)


def signs(r):
    """Positive-prefix totals and negative-prefix counts by rise number."""
    pos = [1]
    neg = [[1]]
    previous = [1]
    for i in range(1, r+1):
        new = [0]*(i+1)
        row = [0]*(i+1)
        for m in range(i+1):
            if 3**m > 1 << i:
                new[m] = previous[m-1] + (previous[m] if m < i else 0)
            else:
                row[m] = neg[-1][m] + (neg[-1][m-1] if m > 0 else 0)
        pos.append(sum(new))
        neg.append(row)
        previous = new
    return pos, neg


def stairs(r):
    """Return the sorted threshold multipliers and corresponding counts.

    At the unique time of least prefix multiplier the reversed past has
    all prefix multipliers below one and the future has them above one.
    """
    pos, neg = signs(r)
    jumps = [(Fraction(1), pos[r])]
    for i in range(1, r+1):
        for m, n in enumerate(neg[i]):
            if n:
                jumps.append((Fraction(1 << i, 3**m), n*pos[r-i]))
    assert len(jumps) == width(r)
    keys, counts, total = [], [], 0
    for u, n in sorted(jumps):
        assert not keys or keys[-1] < u
        total += n
        keys.append(u)
        counts.append(total)
    assert total == 1 << r
    return keys, counts


def minima(r):
    """Brute law of the required initial multiplier over all parity words."""
    distribution = {}
    for word in product((0, 1), repeat=r):
        need, p = Fraction(1), 1
        for i, bit in enumerate(word, 1):
            p *= 3**bit
            need = max(need, Fraction(1 << i, p))
        distribution[need] = 1 + distribution.get(need, 0)
    return distribution


def survives(r, d, h, z):
    p = 3**h
    for i in range(r+1):
        if p < 1 << (d+i):
            return False
        if z & 1:
            z = 3*z+1
            p *= 3
        z //= 2
    return True


def transition_check(r, keys, counts):
    """Rank zero is the rejecting state. Other labels range from 1 to width(r)."""
    if not r:
        return
    previous_keys, previous_counts = stairs(r-1)
    answers = [0]+previous_counts
    for q, expected in zip(keys, counts):
        states = (bisect_right(previous_keys, q/2), bisect_right(previous_keys, 3*q/2))
        assert answers[states[0]] + answers[states[1]] == expected


def compare(r):
    keys, counts = stairs(r)
    transition_check(r, keys, counts)
    if r <= 13:
        deltas = [a-b for a, b in zip(counts, [0]+counts)]
        assert dict(zip(keys, deltas)) == minima(r)
    for d in range(17):
        for h in range(d+1):
            q = Fraction(3**h, 1 << d)
            index = bisect_right(keys, q) - 1
            answer = counts[index] if index >= 0 else 0
            assert number(r, d, h) == answer
            if r <= 8:
                for a, c in [(1, 0), (3**h, 13), (5, 1007), (27, 718)]:
                    assert sum(survives(r, d, h, a*u+c) for u in range(1 << r)) == answer


if __name__ == '__main__':
    for horizon in range(33):
        compare(horizon)
    print('r classes label_bits surviving_from_empty')
    for r in [0, 1, 2, 3, 4, 8, 16, 32, 64, 128]:
        keys, counts = stairs(r)
        assert counts[0] == number(r, 0, 0)
        print(r, width(r), (width(r)-1).bit_length(), counts[0])
    for r in (256, 512, 1024):
        print(r, width(r), (width(r)-1).bit_length(), 'size only')
    for c in (13, 20):
        print('carry', c, 'accepted fifth bits', [u for u in (0, 1) if survives(1, 4, 3, 27*u+c)])
