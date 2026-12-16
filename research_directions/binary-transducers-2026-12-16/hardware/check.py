"""Bit-parallel exhaustive transition checks and complete input/output simulations."""

import argparse
from collections import deque
from pathlib import Path
from random import Random
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent)]
from power import packed, initial_state
from machines import transition, walk


def encode_columns(rows):
    # int.from_bytes avoids shifting very long bit vectors once per bit.
    def pack(col):
        b = bytearray((len(col)+7)//8)
        for j, value in enumerate(col):
            b[j//8] |= value << (j%8)
        return int.from_bytes(b, 'little')

    return [pack(s) for s in zip(*rows)]


def exhaustive(k, slow, block=0):
    """Every edge of the reachable state graph, matching each physical register."""
    net = packed(k, slow, block)
    queue = deque([(k, 0, 0)])
    seen = set(queue)
    tested = 0
    while queue:
        states = []
        while queue and len(states) < 4096:
            q = queue.popleft()
            states.append(q)
            for b in (0, 1):
                u, _ = transition(q, b, slow)
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        mask = (1 << len(states))-1
        codes = encode_columns(initial_state(k, slow, q, block) for q in states)
        for b, end in ((0, 0), (1, 0), (0, 1), (1, 1)):
            want, pins = [], []
            for q in states:
                t, text = transition(q, 0 if end else b, slow)
                done = int(end and q[0] == 0 and q[2] == 0)
                want.append(initial_state(k, slow, t, block))
                pins.append((int(bool(text) and not done), int(text == '1'), done))
            actual, outputs = net.step(codes, dict(reset=0, din=b*mask, eof=end*mask), mask)
            assert actual == encode_columns(want), (k, slow, block, b, end, 'next')
            assert list(outputs.values()) == encode_columns(pins), (k, slow, block, b, end, 'ports')
            tested += len(states)
    return len(seen), tested


def inputs(k, slow, block, xs):
    """All inputs in one simulation. Include clocks spent draining after EOF."""
    net = packed(k, slow, block)
    mask = (1 << len(xs))-1
    state, outs = net.step([mask]*len(net.regs), dict(reset=mask, din=mask, eof=mask), mask)
    assert state == [mask*init for _, init in net.regs] and not any(outs.values())
    assert [i for _, i in net.regs] == initial_state(k, slow, (k, 0, 0), block)
    ys = [walk(k, x, slow) for x in xs]
    results = [0]*len(xs)
    lengths = [0]*len(xs)
    finished = 0
    for j in range(max(x.bit_length() for x in xs) + 3*k + 4):
        data = sum(((x >> j) & 1) << i for i, x in enumerate(xs))
        end = sum(int((x >> j) == 0) << i for i, x in enumerate(xs))
        state, pins = net.step(state, dict(reset=0, din=data | end, eof=end), mask)
        valid, value, done = pins.values()
        assert (finished & ~done) == 0 and (done & valid) == 0
        while valid:
            low = valid & -valid
            i = low.bit_length()-1
            results[i] |= int(bool(value & low)) << lengths[i]
            lengths[i] += 1
            valid ^= low
        finished = done
        if done == mask:
            break
    assert finished == mask and results == ys and lengths == [y.bit_length() for y in ys], (k, slow)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true')
    full = parser.parse_args().full
    rng = Random(37)
    for slow in (False, True):
        hi = (13 if slow else 8) if full else (8 if slow else 5)
        total = tests = 0
        for k in range(hi+1):
            a, b = exhaustive(k, slow)
            total += a
            tests += b
            inputs(k, slow, 0, list(range(1, 1024)))
        for size in [1, 2, 3, 4, 5]:
            exhaustive(5, slow, size)
        print('ordinary' if slow else 'shortcut', 'through', hi, total, 'states,', tests, 'port cases')
        for k in (15, 32, 64, 127) if full else (15, 32):
            xs = [(1 << n)-1 for n in range(1, k+3)]
            xs += [rng.getrandbits(n) or 1 for n in range(1, 3*k+1)]
            inputs(k, slow, 0, xs)
        print('serial checks passed through k =', k)
