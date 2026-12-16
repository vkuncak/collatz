"""Survival through k shortcut steps, on starts X >= 2**k.

The serial, buffered and parallel designs use ordinary digits of X.
Only the parities design requires the orbit parities as inputs.
"""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from aig import AIG, bits, prefixes, reduce_tree
from batch import fit, multiply, summary, sub
from height import first_above, width, advance


def last_bit(k):
    if k < 1:
        raise ValueError('positive deadline required')
    return (3**(first_above(k)-1)).bit_length()


def price(s):
    """Largest q/p below log_3(2) with p <= s, breaking ties by least p."""
    p, q = 1, 0
    for t in range(1, s+1):
        h = first_above(t)-1
        if p*h > q*t:
            p, q = t, h
    return p, q


def schedule(s):
    p, q = price(s)
    n = 1+(s*max(p-q, q)).bit_length()
    return bits(p-q, n), bits(-q, n)


def positive(net, score):
    return net.both(score[-1] ^ 1, net.any(score))


def inspect(net, x, changes):
    """Return the parity trace, carry and conjunction over all nonempty prefixes."""
    trace = []
    _, c = summary(net, x, 20, trace)
    steps = [net.blend(t, *changes) for t in trace]
    scores = prefixes(steps, lambda a, b: net.add(a, b)[:-1])
    alive = net.any([positive(net, score) ^ 1 for score in scores]) ^ 1
    return trace, c, alive


def pow3(net, h, b):
    """3**h modulo 2**b by binary powering, widening with the exponent."""
    val = [1]
    upper = 0
    for bit in reversed(h):
        upper = 2*upper+1
        size = min(b, (3**upper).bit_length())
        sq = fit(multiply(net, val, val), size)
        triple = net.add(sq, [0]+sq[:-1])[:-1]
        val = net.blend(bit, triple, sq)
    return fit(val, b)


def buffered(net, ticks, bit, s):
    """Reuse a buffer of ceil(s/2) bits as a carry after reading the first half."""
    n = len(ticks)
    b = (s+1)//2
    buf = net.bank('buffer', b)
    h = net.bank('rises', n)
    # The b-th input completes the raw buffer. At that edge replace it
    # by the carry and record the rise count and first b comparisons.
    boundary = s-b+1
    load = net.any([t ^ e for t, e in zip(ticks, bits(boundary, n))]) ^ 1
    early = sub(net, bits(boundary, n), ticks, n+1)[-1]
    shifted = buf[1:]+[bit]
    trace, c, ok = inspect(net, shifted, schedule(s))
    total = reduce_tree([fit([t], n) for t in trace],
                        lambda a, b: net.add(a, b)[:-1], bits(0, n))
    # After loading there are at most b more digits. The b low bits of
    # 3**h and of the carry suffice for every remaining parity.
    odd, _, new_c = advance(net, pow3(net, h, b), buf, bit)
    new_h = net.add(h, fit([odd], n))[:-1]
    d = sub(net, bits(s+1, n), ticks, n)  # current position, while running
    p, q = price(s)
    # q*d - p*new_h is negative exactly when the new prefix passes.
    passed = sub(net, multiply(net, bits(q, n), d),
                 multiply(net, bits(p, n), new_h), 2*n+1)[-1]
    buf_next = net.blend(early, shifted, net.blend(load, fit(c, b), new_c))
    h_next = net.blend(load, total, new_h)
    return buf_next+h_next, net.either(early, net.select(load, ok, passed))


def circuit(k, mode):
    s = last_bit(k)
    net = AIG()
    if mode == 'parallel':
        x = [net.input(f'x{i}') for i in range(s)]
        _, _, ok = inspect(net, x, schedule(s))
        return net.finish(0, [], {'high': ok})
    reset = net.input('reset')
    bit = net.input('din')
    ticks = net.bank('left', s.bit_length(), s)
    alive = net.register('alive', 1)
    if mode == 'buffered':
        updates, passed = buffered(net, ticks, bit, s)
    else:
        changes = schedule(s)
        score = net.bank('score', len(changes[0]))
        if mode == 'serial':
            w = width(s)
            q = net.bank('slope', w, 1)
            c = net.bank('carry', w)
            odd, new_q, new_c = advance(net, q, c, bit)
            extra = new_q+new_c
        elif mode == 'parities':
            odd = bit
            extra = []
        else:
            raise ValueError('unknown input mode')
        new_score = net.add(score, net.blend(odd, *changes))[:-1]
        updates = new_score+extra
        passed = positive(net, new_score)
    running = net.any(ticks)
    keep = net.both(alive, net.either(running ^ 1, passed))
    drivers = net.decrement(ticks, running)+[keep]+updates
    return net.finish(reset, drivers, {'done': running ^ 1, 'high': alive})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('mode', choices=['serial', 'buffered', 'parities', 'parallel'])
    parser.add_argument('--aag', type=Path)
    parser.add_argument('--verilog', type=Path, help='for clocked designs only')
    args = parser.parse_args()
    if args.verilog and args.mode == 'parallel':
        parser.error('use --aag for a combinational design')
    net = circuit(args.k, args.mode)
    s = last_bit(args.k)
    print('mode k s p q registers ANDs next_depth output_depth')
    print(args.mode, args.k, s, *price(s), *net.counts())
    if args.aag:
        with args.aag.open('w') as f:
            net.aag(f)
    if args.verilog:
        with args.verilog.open('w') as f:
            net.verilog(f)
