"""Generate a state/output circuit for a fixed Collatz power, low bit first."""

import argparse
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from aig import AIG, bits, prefixes


def parameters(k, slow, block=0):
    if k < 0 or block < 0:
        raise ValueError("nonnegative clock and block size required")
    m = (k+1)//2 if slow else k
    size = min(max(1, m), block or (isqrt(max(1, m)-1)+1))
    groups = (m+size-1)//size
    width = (3**size-1).bit_length()
    return m, size, groups, width


def packed(k, slow=False, block=0):
    """One register assignment per state. Group digits are most significant first."""
    m, size, groups, width = parameters(k, slow, block)
    net = AIG()
    reset = net.input("reset")
    data = net.input("din")
    end = net.input("eof")
    clock = net.bank("left", max(k.bit_length(), 1), k)
    cursor = net.bank("cursor", groups+1, 1)
    pos = net.bank("used", size, 1)
    words = [net.bank(f'carry_{i}', width) for i in range(groups)]

    running = net.any(clock)
    idle = running ^ 1
    active = prefixes(cursor[::-1], net.either)[::-1]
    # One shared small table. Its output is 3**(h mod size).
    radix = 3**size
    powers = [3**i for i in range(size)]
    partial = [net.any([p for p, q in zip(pos, powers) if (q >> j) & 1])
               for j in range(width)]
    incoming = net.both(data, end ^ 1)
    # Each odd multiplier passes the bit on, XOR its own low carry bit.
    lane = prefixes([incoming] + [w[0] for w in words], net.xor)
    parity = lane[-1]
    push = net.both(running, parity)
    advance = net.both(push, pos[-1])
    next_cursor = net.blend(advance, [0]+cursor[:-1], cursor)
    next_pos = net.blend(push, [pos[-1]]+pos[:-1], pos)

    digits = []
    for i, word in enumerate(words):
        q = net.blend(cursor[i], partial, bits(radix, width))
        value = net.add(word, [net.both(lane[i], t) for t in q])
        half = value[1:]
        # Append ternary 2 to the current group on a rise. The active case fits.
        triple = net.add(half, [0]+half[:-1])[:width]
        enlarged = net.add(triple, bits(2, width))[:width]
        new = net.blend(net.both(push, cursor[i]), enlarged, half)
        digits.extend(net.both(active[i], t) for t in new)

    left = net.decrement(clock, running)
    last_odd = 0
    if slow:
        more = net.any(clock[1:])
        left = net.decrement(left, net.both(push, more))
        last_odd = net.both(push, more ^ 1)
    empty = net.any([v for word in words for v in word]) ^ 1
    done = net.both(end, net.both(idle, empty))
    valid = net.both(done ^ 1, net.either(idle, last_odd))
    out = net.both(idle, parity)  # a last unhalved rise emits a low zero
    return net.finish(reset, left + next_cursor + next_pos + digits,
                      {'valid': valid, 'dout': out, 'done': done})


def initial_state(k, slow, state, block=0):
    """Bit assignment of an arbitrary reachable (r,h,c) for independent checks."""
    r, h, c = state
    m, size, groups, width = parameters(k, slow, block)
    assert r <= k and h <= m and 0 <= c < 3**h
    full, part = divmod(h, size)
    result = bits(r, max(k.bit_length(), 1))
    result += bits(1 << full, groups+1)
    result += bits(1 << part, size)
    for i in range(groups):
        high = max(0, h-i*size)
        low = max(0, high-size)
        digit = c // (3**low) % (3**(high-low))
        result += bits(digit, width)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('--ordinary', action='store_true', help='odd step costs one tick before halving')
    parser.add_argument('--block', type=int, default=0, help='trits per group (default ceil(sqrt(m)))')
    parser.add_argument('--aag', type=Path, help='write ASCII AIGER')
    parser.add_argument('--verilog', type=Path, help='write synthesizable Verilog')
    args = parser.parse_args()
    design = packed(args.k, args.ordinary, args.block)
    print('registers ANDs next_depth output_depth')
    print(*design.counts())
    if args.aag:
        with args.aag.open('w') as f:
            design.aag(f)
    if args.verilog:
        with args.verilog.open('w') as f:
            design.verilog(f)


if __name__ == '__main__':
    main()
