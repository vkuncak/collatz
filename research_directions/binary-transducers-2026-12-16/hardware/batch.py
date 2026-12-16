"""Exact shortcut power as a combinational AND-inverter graph.

The balanced tree transforms a word of a+b bits by processing a low bits,
transforming b higher bits, then processing that b-bit result. The two
child applications are different logic even when their definitions agree.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from aig import AIG, bits


def fit(a, n):
    return a[:n] + [0]*max(0, n-len(a))


def width(k):
    return (3**k).bit_length()


def add(net, a, b, size):
    return net.add(fit(a, size), fit(b, size))[:size]


def sub(net, a, b, size):
    # -(~a + b) - 1 = a - b. Each word here has size bits.
    return [z ^ 1 for z in add(net, [x ^ 1 for x in fit(a, size)], b, size)]


def school(net, a, b):
    size = len(a)+len(b)
    rows = [[0]*i + [net.both(x, y) for x in a] for i, y in enumerate(b)]
    while len(rows) > 1:
        rows = [add(net, x, y, size) for x, y in zip(rows[::2], rows[1::2])] + (
            rows[-1:] if len(rows) % 2 else [])
    return fit(rows[0] if rows else [], size)


def multiply(net, a, b, cutoff=20):
    """Karatsuba with three half-size products, using absolute differences."""
    size = len(a)+len(b)
    n = max(len(a), len(b))
    if n <= cutoff or min(len(a), len(b)) <= 2:
        return school(net, a, b)
    half = (n+1)//2
    m = 2*half+1

    def diff(word):
        lo, hi = fit(word, half), fit(word[half:], half)
        # Absolute value via two half-width subtractions and a selector.
        u = sub(net, lo, hi, half+1)
        v = sub(net, hi, lo, half)
        return lo, hi, net.blend(u[-1], v, u[:-1]), u[-1]

    a0, a1, da, sa = diff(a)
    b0, b1, db, sb = diff(b)
    lo = multiply(net, a0, b0, cutoff)
    hi = multiply(net, a1, b1, cutoff)
    prod = multiply(net, da, db, cutoff)
    both = add(net, lo, hi, m)
    cross = net.blend(net.xor(sa, sb), add(net, both, prod, m), sub(net, both, prod, m))
    return add(net, lo+hi, [0]*half+cross, size)


def summary(net, x, cutoff, trace=None):
    """Optionally collect the successive input parities at the leaves."""
    k = len(x)
    if k == 1:
        if trace is not None:
            trace.append(x[0])
        return [1, x[0]], [0, x[0]]
    a = k//2
    b = k-a
    q, c = summary(net, x[:a], cutoff, trace)
    mid = add(net, multiply(net, q, x[a:], cutoff), c, len(q)+b)
    p, e = summary(net, mid[:b], cutoff, trace)
    value = add(net, multiply(net, p, mid[b:], cutoff), e, width(k))
    return fit(multiply(net, p, q, cutoff), width(k)), value


def power(net, x, k, cutoff):
    q, c = summary(net, fit(x, k), cutoff)
    if len(x) <= k:
        return c
    return add(net, multiply(net, q, x[k:], cutoff), c, width(k)+len(x)-k)


def unroll(net, x, k, cutoff):
    del cutoff
    n = len(x)
    for i in range(1, k+1):
        # T^i(x)+1 <= (3/2)^i * 2^n
        size = n + width(i)-i
        half = fit(x[1:], size)
        triple = add(net, half, [0]+half, size)
        raised = add(net, triple, [0, 1], size)
        x = net.blend(x[0], raised, half)
    return x


def decision(k, threshold, cutoff=20):
    """One bit, for the same implicit leading one as height.py."""
    if not 1 <= threshold <= k or cutoff < 2:
        raise ValueError("require 1 <= threshold <= k and cutoff >= 2")
    net = AIG()
    x = [net.input(f'x{i}') for i in range(k)]
    q, _ = summary(net, x, cutoff)
    t = bits((1 << len(q))-3**threshold, len(q))
    return net.finish(0, [], {'high': net.add(q, t)[-1]})


def design(k, n=None, method=power, cutoff=20):
    if n is None:
        n = k
    if k < 1 or n < 1 or cutoff < 2:
        raise ValueError("positive k and n and cutoff of at least two required")
    net = AIG()
    x = [net.input(f'x{i}') for i in range(n)]
    y = method(net, x, k, cutoff)
    # With n<k, use the same output width as the naive circuit.
    size = n+width(k)-k
    return net.finish(0, [], {f'y{i}': b for i, b in enumerate(fit(y, size))})


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('k', type=int)
    args.add_argument('--inputs', type=int)
    args.add_argument('--unroll', action='store_true')
    args.add_argument('--cutoff', type=int, default=20)
    args.add_argument('--aag', type=Path)
    args.add_argument('--threshold', type=int, help='only decide the height band on exactly k bits')
    opt = args.parse_args()
    if opt.threshold is None:
        net = design(opt.k, opt.inputs, unroll if opt.unroll else power, opt.cutoff)
    else:
        if opt.inputs is not None or opt.unroll:
            args.error('cannot combine --threshold with --inputs or --unroll')
        net = decision(opt.k, opt.threshold, opt.cutoff)
    _, gates, _, depth = net.counts()
    print('k inputs outputs ANDs depth')
    print(opt.k, len(net.inputs), len(net.outputs), gates, depth)
    if opt.aag:
        with opt.aag.open('w') as f:
            net.aag(f)
