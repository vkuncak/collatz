"""One integer comparison per rising run in a shortcut block.

The score is local to each block. The value at its first maximum
is one candidate. Only the maximum *across rows and blocks*, including
the initial value, is covered by the record theorem. A row can miss.
"""
import argparse
from typing import NamedTuple

from peaks import shortcut

RISE = 232565518
FALL = 397573379
LIMIT = 1 << 33


class Block(NamedTuple):
    end: int
    time: int
    candidate: int
    score: int


def block(x, n):
    """Return the final state and the first highest-scoring prefix."""
    if x < 1 or not 0 <= n <= LIMIT:
        raise ValueError("Use a positive start and 0 <= steps <= 2**33")
    y, height = x, x
    i = s = best = time = 0
    while i < n:
        z = y + 1
        a = min(n-i, (z & -z).bit_length()-1)
        y = (z >> a) * 3**a - 1
        i += a
        s += a * RISE
        if s > best:
            time, height, best = i, y, s
        if i < n:
            y //= 2
            i += 1
            s -= FALL
    return Block(y, time, height, best)


def direct(x, n):
    """Single steps. Use exact multipliers for ordering the candidates."""
    y = actual = choice = x
    h = j = when = peak = 0
    for i in range(1, n+1):
        h += y % 2
        y = shortcut(y)
        if y > actual:
            peak, actual = i, y
        if 3**h << when > 3**j << i:
            j, when, choice = h, i, y
    return Block(y, when, choice, j*(RISE+FALL)-when*FALL), peak, actual


def small(k):
    """Independently check the premise using powers, including time zero."""
    edge = 1 << k
    longest = records = 0
    for x in range(edge//2, edge):
        y = height = x
        h = when = j = 0
        for i in range(1, 133):
            h += y % 2
            y = shortcut(y)
            if y < edge:
                longest = max(i, longest)
                break
            if y > height:
                assert 3**h << when > 3**j << i, (k, x, i)
                height = y
                records += 1
            if 3**h << when > 3**j << i:
                when, j = i, h
        else:
            raise AssertionError((k, x, "no exit"))
    return longest, records


def check():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    assert max(RISE, FALL)*LIMIT < 2**63
    for x in range(1, 1024):
        for n in (*range(17), 31, 64, 127):
            assert block(x, n) == direct(x, n)[0]
    print("Checked 20,460 short blocks against exact power comparisons.")
    print("k starts latest_first_exit row_records_before_exit")
    for k in range(1, 19):
        print(k, 1 << (k-1), *small(k))
    print("start length end score_time candidate best_score peak_time actual_peak")
    for x, n in ((151, 12), (27, 70), (387, 36), (77671, 31),
                 (2**64-1, 77), (2**71-1, 313)):
        result, t, y = direct(x, n)
        assert block(x, n) == result
        print(x, n, *result, t, y)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--block", nargs=2, type=int, metavar=("START", "LENGTH"))
    args = parser.parse_args()
    if args.block is None:
        check()
    else:
        print(block(*args.block))
