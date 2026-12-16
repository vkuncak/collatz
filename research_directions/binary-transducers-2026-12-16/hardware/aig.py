"""A small AND-inverter graph builder with latches, simulation and exporters.

Literal 2*i is variable i, 2*i+1 its complement. The constants are 0 and
1. Wires and complementation are free in the size and depth reports.
"""

from dataclasses import dataclass


class AIG:
    def __init__(self):
        self.inputs = []
        self.regs = []
        self.gates = []
        self.cache = {}

    def input(self, name):
        assert not self.regs and not self.gates
        self.inputs.append(name)
        return len(self.inputs)*2

    def register(self, name, init):
        assert not self.gates
        self.regs.append((name, init))
        return (len(self.inputs) + len(self.regs))*2

    def bank(self, name, width, value=0):
        assert 0 <= value < (1 << width)
        return [self.register(f'{name}_{i}', (value >> i) & 1)
                for i in range(width)]

    def both(self, a, b):
        if a > b:
            a, b = b, a
        if a == 0 or a == (b ^ 1):
            return 0
        if a == 1 or a == b:
            return b
        key = a, b
        if key not in self.cache:
            self.gates.append(key)
            self.cache[key] = 2*(len(self.inputs) + len(self.regs) + len(self.gates))
        return self.cache[key]

    def either(self, a, b):
        return self.both(a ^ 1, b ^ 1) ^ 1

    def xor(self, a, b):
        return self.both(self.either(a, b), self.both(a, b) ^ 1)

    def select(self, cond, yes, no):
        if yes == no:
            return yes
        return self.either(self.both(cond, yes), self.both(cond ^ 1, no))

    def blend(self, cond, yes, no):
        assert len(yes) == len(no)
        return [self.select(cond, y, n) for y, n in zip(yes, no)]

    def any(self, xs):
        return reduce_tree(xs, self.either, 0)

    def add(self, a, b):
        """Little-endian addition, returning one extra bit. Linear-size prefix tree."""
        assert len(a) == len(b)

        def combine(lo, hi):
            g, p = lo
            h, q = hi
            return self.either(h, self.both(q, g)), self.both(q, p)

        pairs = [(self.both(x, y), self.xor(x, y)) for x, y in zip(a, b)]
        carries = [0] + [g for g, _ in prefixes(pairs, combine)]
        return [self.xor(p, c) for (_, p), c in zip(pairs, carries)] + [carries[-1]]

    def decrement(self, vector, enable):
        empty = prefixes([x ^ 1 for x in vector], self.both)
        return [self.xor(x, self.both(enable, z))
                for x, z in zip(vector, [1]+empty)]

    def finish(self, reset, next_bits, outputs):
        """Include synchronous reset muxes, then prune unreachable logic."""
        assert len(next_bits) == len(self.regs)
        drivers = [self.select(reset, start, lit)
                   for (_, start), lit in zip(self.regs, next_bits)]
        outputs = {name: self.both(reset ^ 1, lit) for name, lit in outputs.items()}
        boundary = len(self.inputs) + len(self.regs)
        used = {lit//2 for lit in drivers + list(outputs.values())}
        for j in reversed(range(len(self.gates))):
            if boundary+j+1 in used:
                used.update(lit//2 for lit in self.gates[j])
        mapping = {i: i for i in range(boundary+1)}

        def remap(lit):
            return 2*mapping[lit//2] + (lit & 1)

        gates = []
        for j, (a, b) in enumerate(self.gates, boundary+1):
            if j in used:
                gates.append((remap(a), remap(b)))
                mapping[j] = boundary + len(gates)
        return Network(self.inputs, self.regs, gates, list(map(remap, drivers)),
                       {name: remap(t) for name, t in outputs.items()})


def reduce_tree(xs, combine, empty):
    while len(xs) > 1:
        ys = [combine(x, y) for x, y in zip(xs[::2], xs[1::2])]
        if len(xs) % 2:
            ys.append(xs[-1])
        xs = ys
    return xs[0] if xs else empty


def prefixes(xs, combine):
    """All inclusive prefixes via pair contraction and expansion (Brent-Kung)."""
    if len(xs) < 2:
        return xs
    half = prefixes([combine(x, y) for x, y in zip(xs[::2], xs[1::2])], combine)
    return [xs[0]] + [half[i//2] if i%2 else combine(half[i//2-1], xs[i])
                      for i in range(1, len(xs))]


def bits(value, size):
    return [(value >> i) & 1 for i in range(size)]


@dataclass
class Network:
    inputs: list
    regs: list
    gates: list
    drivers: list
    outputs: dict

    def counts(self):
        level = [0]*(1+len(self.inputs)+len(self.regs))
        for a, b in self.gates:
            level.append(1+max(level[a//2], level[b//2]))
        return (len(self.regs), len(self.gates),
                max((level[t//2] for t in self.drivers), default=0),
                max(level[t//2] for t in self.outputs.values()))

    def step(self, state, inputs, mask=1):
        """Bit-parallel simulation of all ANDs. Mask identifies the active lanes."""
        assert len(state) == len(self.regs)
        val = [0] + [inputs[name] for name in self.inputs] + list(state)

        def read(t):
            return val[t//2] ^ (mask if t & 1 else 0)

        for a, b in self.gates:
            val.append(read(a) & read(b))
        return [read(t) for t in self.drivers], {s: read(t) for s, t in self.outputs.items()}

    def aag(self, out):
        """ASCII AIGER 1.9, explicit initial values and synchronous reset."""
        i, r, a = len(self.inputs), len(self.regs), len(self.gates)
        print('aag', i+r+a, i, r, len(self.outputs), a, file=out)
        for j in range(1, i+1):
            print(2*j, file=out)
        for j, ((_, init), d) in enumerate(zip(self.regs, self.drivers), i+1):
            print(2*j, d, init, file=out)
        for t in self.outputs.values():
            print(t, file=out)
        for j, (lo, hi) in enumerate(self.gates, i+r+1):
            print(2*j, hi, lo, file=out)
        for prefix, names in [('i', self.inputs), ('l', [name for name, _ in self.regs]),
                              ('o', self.outputs)]:
            for j, name in enumerate(names):
                print(f'{prefix}{j} {name}', file=out)
        print('c\nLow-first fixed Collatz power. See hardware/README.md.', file=out)

    def verilog(self, out):
        """Synthesizable one-module Verilog. Pulse reset before using the engine."""
        n, r = len(self.inputs), len(self.regs)
        ports = ['input wire clk'] + ['input wire '+s for s in self.inputs]
        ports += ['output wire '+s for s in self.outputs]
        print('module collatz_power(' + ', '.join(ports) + ');', file=out)
        print(f'  reg [{r-1}:0] q;', file=out)

        def ref(t):
            if t < 2:
                return "1'b" + str(t)
            i = t//2-1
            if i < n:
                s = self.inputs[i]
            elif i < n+r:
                s = f'q[{i-n}]'
            else:
                s = f'g{i-n-r}'
            return ('~' if t & 1 else '') + s

        for j, (a, b) in enumerate(self.gates):
            print(f'  wire g{j} = {ref(a)} & {ref(b)};', file=out)
        for name, t in self.outputs.items():
            print(f'  assign {name} = {ref(t)};', file=out)
        print('  always @(posedge clk) begin', file=out)
        for j, t in enumerate(self.drivers):
            print(f'    q[{j}] <= {ref(t)};', file=out)
        print('  end\nendmodule', file=out)
