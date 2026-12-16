"""Exact finite quotients for one height decision, and circuit/height checks."""

from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here / 'hardware')]
from height import first_above, width, circuit
from machines import walk
from check import encode_columns


def key(k, d, B, h, c):
    if h >= B:
        return True
    if h + k-d < B:
        return False
    return h, c % (1 << (k-d))


def successors(k, d, B, state):
    if state is True or state is False:
        return state, state
    h, c = state
    out = []
    for z in (c, c+3**h):
        bit = z % 2
        new_c = (3*z+1 if bit else z)//2
        out.append(key(k, d+1, B, h+bit, new_c))
    return tuple(out)


def sizes(k, B):
    """One live class per key, with all always-no cases in the single sink."""
    current = {key(k, 0, B, 0, 0)}
    profile = []
    for d in range(k+1):
        current.discard(False)
        profile.append(len(current))
        current = {z for s in current for z in successors(k, d, B, s)}
    return 1+sum(profile), max(profile)


def brute(k, B, heights):
    """Different suffix truth tables give the minimal layered automaton."""
    answers = bytes(n >= 3**B for n in heights)
    profile = []
    for d in range(k+1):
        signatures = {}
        for v in range(1 << d):
            x = v
            h = 0
            for _ in range(d):
                h += x % 2
                x = (3*x+1 if x % 2 else x)//2
            signature = answers[v::1 << d]
            s = key(k, d, B, h, x)
            assert signatures.setdefault(signature, s) == s
        assert len(set(signatures.values())) == len(signatures)
        profile.append(sum(any(a) for a in signatures))
    assert (1+sum(profile), max(profile)) == sizes(k, B)


def network(k, B, xs, heights):
    net = circuit(k, B)
    mask = (1 << len(xs))-1
    regs, _ = net.step([mask]*len(net.regs), dict(reset=mask, din=mask), mask)
    for col in encode_columns(tuple((x >> i) & 1 for i in range(k)) for x in xs):
        regs, pins = net.step(regs, dict(reset=0, din=col), mask)
        assert not pins['done']
    _, pins = net.step(regs, dict(reset=0, din=0), mask)
    assert pins['done'] == mask
    desired = encode_columns((int(y >= 3**B),) for y in heights)[0]
    assert desired == pins['high']
    if B == first_above(k):
        for i, x in enumerate(xs):
            large = (1 << k) + x
            high = bool(desired & (1 << i))
            assert (heights[i] < large) != high
            lifted = large + ((x*x+1) << k)
            assert (walk(k, lifted, False) < lifted) != high


if __name__ == '__main__':
    for k in range(1, 13):
        xs = list(range(1 << k))
        ys = [walk(k, (1 << k)+x, False) for x in xs]
        for B in range(1, k+1):
            brute(k, B, ys)
            network(k, B, xs, ys)
    print('checked all truth tables and networks through k=12')
    print('k B complete_DFA max_live_layer')
    for k in range(4, 33, 4):
        B = first_above(k)
        print(k, B, *sizes(k, B))
    print('k B width registers ANDs next_depth output_depth')
    for k in (16, 32, 64, 128, 256, 1024):
        B = first_above(k)
        print(k, B, width(k), *circuit(k, B).counts())
        if k <= 128:
            xs = [0, 1, (1 << k)-1] + [pow(11, i, 1 << k) for i in range(1, 401)]
            network(k, B, xs, [walk(k, (1 << k)+x, False) for x in xs])
