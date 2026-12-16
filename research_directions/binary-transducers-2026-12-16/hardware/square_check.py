"""Check powers built by squaring, both streaming and combinational."""
from pathlib import Path
import random
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent)]
from aig import AIG, bits
from batch import decision, design, power, unroll, summary, multiply
from check import encode_columns
from machines import walk, step, transition
from square import chain, plan


def transduce(k, d, x, slow):
    q = (k, 0, 0)
    out = []
    for i in range(d):
        q, word = transition(q, x >> i & 1, slow)
        out.extend(word)
    return q, ''.join(out)


def fusion(k, j, d, x, slow):
    (r, h, c), w = transduce(k, d, x, slow)
    (s, g, e), v = transduce(j, len(w), int(w[::-1] or '0', 2), slow)
    assert r == 0 or (s, g, e) == (j, 0, 0)
    assert transduce(k+j, d, x, slow) == ((r+s, h+g, 3**g*c+e), v)


def serial(k, block, xs):
    machine = chain(k, block)
    mask = (1 << len(xs))-1
    regs, pins = machine.step([mask]*len(machine.regs), dict(reset=mask, din=mask, eof=mask), mask)
    assert not any(pins.values())
    expect = [walk(k, x, False) for x in xs]
    delay = k+(k-1)//block
    for t in range(delay+max(x.bit_length() for x in expect)+3):
        data, end = encode_columns(((x >> t) & 1, int(x >> t == 0)) for x in xs)
        regs, pins = machine.step(regs, dict(reset=0, din=data|end, eof=end), mask)
        if t < delay:
            assert not any(pins.values())
        else:
            j = t-delay
            want = encode_columns((int(y >> j != 0), (y >> j) & 1, int(y >> j == 0))
                                  for y in expect)
            assert list(pins.values()) == want, (k, block, t)


def combinational(net, xs, ys):
    rows = encode_columns(bits(x, len(net.inputs)) for x in xs)
    _, pins = net.step([], dict(zip(net.inputs, rows)), (1 << len(xs))-1)
    assert all(y.bit_length() <= len(pins) for y in ys)
    assert list(pins.values()) == encode_columns(bits(y, len(pins)) for y in ys)


def pairs(k):
    net = AIG()
    q, c = summary(net, [net.input(f'x{i}') for i in range(k)], 3)
    design = net.finish(0, [], {f'z{i}': y for i, y in enumerate(q+c)})
    xs = list(range(1 << k))
    ys = []
    for x in xs:
        h = 0
        for _ in range(k):
            h += x % 2
            x = step(x, False)
        ys.append(3**h + (x << len(q)))
    combinational(design, xs, ys)


def products(a, b):
    net = AIG()
    data = [net.input(f'x{i}') for i in range(a+b)]
    prod = multiply(net, data[:a], data[a:], 2)
    design = net.finish(0, [], {f'y{i}': y for i, y in enumerate(prod)})
    xs = list(range(1 << (a+b)))
    combinational(design, xs, [(x >> a)*(x % (1 << a)) for x in xs])


if __name__ == '__main__':
    rng = random.Random(28)
    for k in range(9):
        for j in range(9):
            for d in range(9):
                for x in range(1 << d):
                    for slow in (True, False):
                        fusion(k, j, d, x, slow)
    print('prefix composition passed')
    for k in range(1, 1025):
        seen = {1}
        for n, a, b in plan(k):
            assert a in seen and b in seen and a+b == n
            seen.add(n)
        assert k in seen and len(seen)-1 <= 2*(k.bit_length()-1)
    for k in (1, 2, 3, 4, 7, 8, 13, 16, 31, 64):
        xs = list(range(1, 1024)) if k < 17 else [rng.getrandbits(n) or 1 for n in range(1, 135)]
        for block in set((1, 3, k)):
            serial(k, block, xs)
    print('plans, output, EOF and delay passed')
    for a in range(1, 8):
        for b in range(1, 8):
            products(a, b)
    for k in range(1, 13):
        pairs(k)
        xs = list(range(1 << k))
        ys = [walk(k, (1 << k)+x, False) for x in xs]
        for threshold in range(1, k+1):
            high = [int(y >= 3**threshold) for y in ys]
            combinational(decision(k, threshold, 3), xs, high)
            for bit in range(k):
                assert any(high[x] != high[x ^ (1 << bit)] for x in xs)
    for k in range(1, 14):
        for n in {k, 7, 10}:
            xs = list(range(1 << n))
            for method in (power, unroll):
                combinational(design(k, n, method, 3), xs, [walk(k, x, False) for x in xs])
    print('exhaustive batch tests passed')
    print('k batch_ANDs batch_depth unrolled_ANDs unrolled_depth')
    for k in (4, 8, 16, 32, 64, 128, 256):
        xs = [0, 1, (1 << k)-1] + [rng.getrandbits(k) for _ in range(128)]
        ys = [walk(k, x, False) for x in xs]
        row = []
        for method in (power, unroll):
            net = design(k, method=method)
            combinational(net, xs, ys)
            row.extend(net.counts()[1::2])
            del net
        print(k, *row)
    for k, n in ((48, 97), (96, 7), (15, 251)):
        xs = [(1 << n)-1] + [rng.getrandbits(n) for _ in range(128)]
        combinational(design(k, n), xs, [walk(k, x, False) for x in xs])
    print('large batch tests passed')
