"""Power-by-squaring for a streaming Collatz shortcut, with optional pipelining.

--hierarchy emits the actual shared module definitions (one stage per clock).
--verilog and --aag emit the flattened Boolean DAG. --block L places a link
register after each group of L stages in that DAG. The default L is one.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from aig import AIG


def plan(k):
    """Each entry is a power and the two powers referenced to make it."""
    if k < 1:
        raise ValueError("expect a positive power")
    n = 1
    for digit in bin(k)[3:]:
        yield 2*n, n, n
        n *= 2
        if digit == '1':
            yield n+1, n, 1
            n += 1
    assert n == k


def step(net, state, token):
    # The link codes are 00 bubble, 01 end of file, 10 zero and 11 one.
    # Seen digits within a word never have gaps.
    start, h, l = state
    valid, symbol = token
    b = net.both(valid, symbol)
    end = net.both(valid ^ 1, symbol)
    # 11 copies. Otherwise hl is a two-bit carry for multiplication by 3.
    copy = net.both(h, l)
    nonempty = net.xor(h, l)
    flush = net.both(end, nonempty)
    write = net.both(start ^ 1, net.either(valid, flush))
    done = net.both(end, nonempty ^ 1)
    bit = net.xor(b, net.both(l, h ^ 1))
    next_h = net.either(copy, net.both(b, net.either(h, l)))
    next_l = net.either(copy, net.select(b, net.either(h, l) ^ 1, h))
    # On the first bit use 11 to copy and 10 for 3u+2.
    new = [net.both(start, valid ^ 1),
           net.select(start, valid, next_h),
           net.select(start, net.both(valid, b ^ 1), next_l)]
    return new, (write, net.either(done, net.both(write, bit)))


def chain(k, block=1):
    if k < 1 or block < 1:
        raise ValueError("positive k and block required")
    net = AIG()
    reset, bit, end = [net.input(s) for s in ('reset', 'din', 'eof')]
    cells = [net.bank(f'cell{n}', 3, 1) for n in range(k)]
    links = [net.bank(f'link{n}', 2) for n in range((k-1)//block)]
    token = (end ^ 1, net.either(end, bit))
    drivers, connections = [], []
    for i, cell in enumerate(cells, 1):
        new, token = step(net, cell, token)
        drivers.extend(new)
        if i % block == 0 and i < k:
            connections.extend(token)
            token = links[i//block-1]
    valid, symbol = token
    return net.finish(reset, drivers+connections, {
        'valid': valid,
        'dout': net.both(valid, symbol),
        'done': net.both(valid ^ 1, symbol)})


BASE = """// low-end first, 00 idle, 01 end, 10 zero, 11 one
module p1(input wire clk, reset, input wire [1:0] a, output wire [1:0] z);
  reg start, h, l;
  wire valid = a[1];
  wire b = valid & a[0];
  wire last = !valid & a[0];
  wire copy = h & l;
  wire flush = h ^ l;
  wire write = !start & (valid | (last & flush));
  wire digit = b ^ (l & !h);
  assign z = {write, (last & !flush) | (write & digit)};
  always @(posedge clk) begin
    if (reset) {start,h,l} <= 3'b100;
    else begin
      start <= start & !valid;
      h <= start ? valid : copy | (b & (h | l));
      l <= start ? valid & !b : copy | (b ? !(h | l) : h);
    end
  end
endmodule"""


def hierarchy(k, out):
    print(BASE, file=out)
    for n, a, b in plan(k):
        print(f"""module p{n}(input wire clk, reset, input wire [1:0] a, output wire [1:0] z);
  wire [1:0] w;
  reg [1:0] link;
  p{a} left(clk, reset, a, w);
  always @(posedge clk) link <= reset ? 2'b00 : w;
  p{b} right(clk, reset, link, z);
endmodule""", file=out)
    print(f"""module collatz_power(input wire clk, reset, din, eof, output wire valid, dout, done);
  wire [1:0] z;
  p{k} body(clk, reset, {{!eof, eof | din}}, z);
  assign valid = !reset & z[1];
  assign dout = valid & z[0];
  assign done = !reset & !z[1] & z[0];
endmodule""", file=out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('--block', type=int, default=1)
    parser.add_argument('--hierarchy', type=Path)
    parser.add_argument('--verilog', type=Path)
    parser.add_argument('--aag', type=Path)
    args = parser.parse_args()
    if args.hierarchy:
        if args.block != 1:
            parser.error("hierarchical version has one stage per clock")
        with args.hierarchy.open('w') as f:
            hierarchy(args.k, f)
        print('joins', len(list(plan(args.k))))
    # Requesting just a hierarchy must never instantiate the whole power.
    if not args.hierarchy or args.aag or args.verilog:
        design = chain(args.k, args.block)
        print('k block delay registers ANDs next_depth output_depth')
        print(args.k, args.block, args.k+(args.k-1)//args.block, *design.counts())
        if args.aag:
            with args.aag.open('w') as f:
                design.aag(f)
        if args.verilog:
            with args.verilog.open('w') as f:
                design.verilog(f)
