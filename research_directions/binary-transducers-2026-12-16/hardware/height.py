"""A hardware decision on a k-bit word, with an implicit one at position k.

The default threshold also makes the complement the actual descent test
for every start at least 2**k with these low k bits.
"""

from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from aig import AIG, bits


def first_above(k):
    """Least B with 3**B >= 2**k. The comparison uses integers only."""
    lo, hi = 0, k
    while lo < hi:
        mid = (lo+hi)//2
        if 3**mid >= 1 << k:
            hi = mid
        else:
            lo = mid+1
    return lo


def width(k):
    """Least W with 3**(k-W) <= 2**W. All powers and shifts are exact."""
    lo, hi = 0, k
    while lo < hi:
        mid = (lo+hi)//2
        if 3**(k-mid) <= 1 << mid:
            hi = mid
        else:
            lo = mid+1
    return lo


def advance(net, q, c, bit):
    """One low-first bit. The extra carry from adding q is used before truncation."""
    w = len(c)
    z = net.add(c, [net.both(bit, t) for t in q])
    odd, half = z[0], z[1:]

    def triple(x):
        return net.add(x, [0]+x[:-1])[:w]

    next_c = net.blend(odd, net.add(triple(half), bits(2, w))[:w], half)
    next_q = net.blend(odd, triple(q), q)
    return odd, next_q, next_c


def circuit(k, threshold):
    if not 1 <= threshold <= k:
        raise ValueError("require 1 <= threshold <= power")
    w = width(k)
    net = AIG()
    reset = net.input("reset")
    bit = net.input("din")
    ticks = net.bank("left", k.bit_length(), k)
    rises = net.bank("needed", threshold.bit_length(), threshold)
    q = net.bank("slope", w, 1)
    c = net.bank("carry", w)
    running = net.any(ticks)
    more = net.any(rises)
    odd, next_q, next_c = advance(net, q, c, bit)
    drivers = net.decrement(ticks, running)
    drivers += net.decrement(rises, net.both(net.both(odd, running), more))
    # After k bits the result is latched. No further arithmetic is observed.
    drivers += next_q + next_c
    return net.finish(reset, drivers, {'done': running ^ 1, 'high': more ^ 1})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('--threshold', type=int, help='B for the height 3**B')
    parser.add_argument('--aag', type=Path)
    parser.add_argument('--verilog', type=Path)
    args = parser.parse_args()
    k = args.k
    B = first_above(k) if args.threshold is None else args.threshold
    design = circuit(k, B)
    print('k B width registers ANDs next_depth output_depth')
    print(k, B, width(k), *design.counts())
    if args.aag:
        with args.aag.open('w') as f:
            design.aag(f)
    if args.verilog:
        with args.verilog.open('w') as f:
            design.verilog(f)
