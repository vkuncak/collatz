"""Compare four survival circuits to exact integer iteration."""

from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from watch import circuit, last_bit, price
from check import encode_columns
from aig import bits


def reference(k, start):
    x = start
    parities = []
    least = start
    for _ in range(k):
        parities.append(x & 1)
        x = (3*x+1 if x & 1 else x)//2
        least = min(least, x)
    return parities+[int(least >= start)]


def address(trace):
    """Low bits that realize one desired parity word."""
    x = 0
    q, c = 1, 0
    for i, t in enumerate(trace):
        if t != c % 2:
            x += 1 << i
            c += q
        c = (3*c+1 if t else c)//2
        if t:
            q *= 3
    return x


def check(k, xs):
    s = last_bit(k)
    p, q = price(s)
    for i in range(1, s+1):
        for h in range(i+1):
            assert (3**h > 1 << i) == (p*h > q*i)
    raw = encode_columns(bits(x, s) for x in xs)
    ref = encode_columns(reference(k, (1 << k)+x) for x in xs)
    mask = (1 << len(xs))-1
    for mode in ('parities', 'serial', 'buffered', 'parallel'):
        net = circuit(k, mode)
        if mode == 'parallel':
            _, pins = net.step([], dict(zip(net.inputs, raw)), mask)
            assert pins['high'] == ref[-1], (k, mode)
        else:
            state, outs = net.step([mask]*len(net.regs), dict(reset=mask, din=mask), mask)
            assert not any(outs.values()) and state == [mask*a for _, a in net.regs]
            for col in (ref[:s] if mode == 'parities' else raw):
                state, pins = net.step(state, dict(reset=0, din=col), mask)
                assert pins['done'] == 0, (k, mode)
            for col in (0, mask, 0):
                state, pins = net.step(state, dict(reset=0, din=col), mask)
                assert pins == dict(done=mask, high=ref[-1]), (k, mode)
        if k >= 16:
            print(k, s, p, q, mode, *net.counts())


if __name__ == '__main__':
    rng = Random(17)
    for k in range(1, 14):
        check(k, list(range(1 << k)))
    print('all low words, all modes passed through k=13')
    print('k s p q mode registers ANDs next_depth output_depth')
    for k in (16, 31, 32, 48, 64, 65, 127, 128):
        xs = [rng.getrandbits(k) for _ in range(256)]
        # Test every possible first crossing and both sides of it.
        for h in range(k+1):
            xs.append(address([1]*h+[0]*(k-h)))
            t = (3**h).bit_length()
            if t <= k:
                xs.append(address([1]*h+[0]*(t-h)+[1]*(k-t)))
                xs.append(address([1]*h+[0]*(t-h-1)+[1]*(k-t+1)))
        check(k, xs)
    for k in (256, 1024):
        s = last_bit(k)
        for mode in ('serial', 'parities'):
            print(k, s, *price(s), mode, *circuit(k, mode).counts())
