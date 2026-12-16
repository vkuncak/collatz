"""Exact sizes and certified-by-formula lower estimates for the survival decision."""

from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here / 'hardware')]
from machines import step
from watch import last_bit
from watch_check import reference


def key(k, s, d, h, c):
    if 3**h < 1 << d:
        return False
    if 3**h >= 1 << k:
        return True
    return h, c % (1 << (s-d))


def sizes(k):
    s = last_bit(k)
    layer = {(0, 0)}
    profile = []
    for d in range(k+1):
        profile.append(len(layer))
        nxt = set()
        for node in layer:
            if node is True:
                nxt.add(True)
            else:
                h, c = node
                for z in (c, c+3**h):
                    nxt.add(key(k, s, d+1, h+z % 2, step(z, False)))
        nxt.discard(False)   # global rejecting sink
        layer = nxt
    return 1+sum(profile), max(profile)


def brute(k):
    """Truth tables for all suffixes using the actual trajectory."""
    s = last_bit(k)
    answers = bytes(reference(k, (1 << k)+x)[-1] for x in range(1 << k))
    profile = []
    for d in range(k+1):
        groups = {}
        for x in range(1 << d):
            sig = answers[x::1 << d]
            c, h = x, 0
            label = (0, 0)
            for j in range(1, d+1):
                h += c % 2
                c = step(c, False)
                label = key(k, s, j, h, c)
                if label is False:
                    break
            assert groups.setdefault(sig, label) == label
        assert len(set(groups.values())) == len(groups)
        profile.append(sum(any(a) for a in groups))
    assert (1+sum(profile), max(profile)) == sizes(k)
    assert any(answers[x] != answers[x ^ (1 << (s-1))] for x in range(1 << k))
    if s < k:
        assert answers[:1 << s] == answers[1 << s:]


def ceiling(a, b):
    return (a+b-1)//b


def lower(k):
    """Live classes in one layer. Separate counts h, bound collisions per residue."""
    s = last_bit(k)
    paths = [1]
    best = 0, 0
    for d in range(s):
        total = int(3**d >= 1 << k)
        for h, n in enumerate(paths):
            if n and 3**h < 1 << k:
                lifts = ceiling(3**h, 1 << (s-d))
                # For d >= 2 all survivors start with two rises, so they
                # agree modulo 4. The correction is between 0 and h/3.
                per_carry = 1+h//12
                total += ceiling(n, lifts*per_carry)
        best = max(best, (total, d))
        paths = [a+b if 3**h >= 1 << (d+1) else 0
                 for h, (a, b) in enumerate(zip(paths+[0], [0]+paths))]
    return best


if __name__ == '__main__':
    for k in range(1, 17):
        brute(k)
    print('checked full suffix partitions and last necessary bit through k=16')
    print('k s complete_DFA max_live_layer lower at_depth')
    for k in range(4, 41, 4):
        count, peak = sizes(k)
        n, at = lower(k)
        assert n <= peak
        print(k, last_bit(k), count, peak, n, at)
    print('k s lower at_depth required_bits')
    for k in (48, 64, 128, 256, 1024):
        n, at = lower(k)
        print(k, last_bit(k), n, at, (n-1).bit_length())
