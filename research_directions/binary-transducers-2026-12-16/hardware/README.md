# A sequential circuit for either clock

[Proof and complexity](../../../research_report/sequential_circuits.md) ·
[Chapter 68](../../../lean/book/Chapter68.html) ·
[State family](../README.md)

Use Python 3.12 or later. No dependencies are needed to generate or
simulate the Boolean network. From this directory, run

~~~sh
python3 -B -I -S power.py 1024
python3 -B -I -S power.py 8 --aag /tmp/t8.aag --verilog /tmp/t8.v
python3 -B -I -S power.py 13 --ordinary --block 3
python3 -B -I -S check.py --full
~~~

The power is a generation parameter. The **input integer has no
fixed width**. The default is the exact shortcut. Choose
`--ordinary` for the ordinary map, where a rise followed by its
halving costs two ticks of the mathematical clock. One hardware
cycle can account for both ticks. The count includes reset and the
final drain. Inversion and wires are free. Depth is the maximum
number of two-input AND gates on a path from an input or register
to a next register or to an output, respectively.

## Pins

Sample the outputs before each rising edge. Assert `reset` for a
cycle before each new integer. While `eof` is low, supply one bit
on `din` each cycle, least significant first. The input is a
canonical positive binary string ending in 1. Starting with the
cycle **after** that bit, hold `eof` high until `done`. The circuit
ignores `din` during this interval. Capture `dout` on every cycle
with `valid` set, including during input. There is no back pressure.

For $T^3(13)=5$, after reset the following trace lists the pins.

| din | eof | valid | dout | done |
|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 0 |
| 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 0 | 0 |
| 1 | 0 | 1 | 1 | 0 |
| – | 1 | 1 | 0 | 0 |
| – | 1 | 1 | 1 | 0 |
| – | 1 | 0 | 0 | 1 |

## Reproduction

`aig.py` creates a shared AND-inverter graph, simplifies gates,
prunes unused logic and provides a bit-parallel simulator. Both
exporters use that same graph. The ASCII AIGER 1.9 file includes
latch initialization as well as the reset input. The Verilog
module `collatz_power` has a synchronous reset. Neither file is
needed in version control.

`check.py --full` checks every reachable state on two input bits
and both values of `eof` through $T^8$ and $C^{13}$. It compares
**all** registers with the coding of the mathematical successor.
The totals are 60,376 and 29,268 port cases. It also tests group
sizes 1 through 5 at power 5, compares complete answers on
1 through 1,023 across the exhaustive powers, and simulates all-one
and seeded random inputs at powers 15, 32, 64, 127 on both clocks.
These are finite tests. The Python generator is not verified by Lean.

To repeat the independent Verilog test with Icarus Verilog 12, use

~~~sh
iverilog -g2012 -Pbench.K=8 -Pbench.SLOW=0 -o /tmp/t8.vvp /tmp/t8.v bench.sv
vvp /tmp/t8.vvp
~~~

Generate a matching file for each parameter choice. Powers 0, 1, 8
and 13 passed for both clocks, all inputs from 1 through 1,023.
The AIGER reference tools 1.9.9 also read the exported shortcut
power 8. For the input 13 the two valid output bits are 0,1.

~~~sh
aigtoaig /tmp/t8.aag /tmp/t8.aig
printf '100\n010\n000\n010\n010\n011\n011\n011\n011\n011\n011\n011\n.\n' > /tmp/t8.vec
aigsim /tmp/t8.aig /tmp/t8.vec
~~~

The three stimulus positions are reset, din and eof. The three
outputs are valid, dout and done. The reference simulator also
describes the outputs as properties, which we ignore here.

## A circuit returning one bit

[Chapter 70](../../../lean/book/Chapter70.html) asks whether
$T^k(2^k+x)\ge3^B$ for an unsigned $k$-bit word $x$ including zero.
Choose $1\le B\le k$, defaulting to the smallest $B$ with $3^B\ge2^k$.
With this default the output also says whether every lift
$X\ge2^k$ with these low bits has $T^k(X)\ge X$.

~~~sh
python3 -B -I -S height.py 1024
python3 -B -I -S height.py 8 --threshold 6 --aag /tmp/h.aag --verilog /tmp/h.v
iverilog -g2012 -Pheight_bench.K=8 -Pheight_bench.B=6 -o /tmp/h.vvp /tmp/h.v height_bench.sv
vvp /tmp/h.vvp
~~~

This is a separate design with the same top-level module name.
Assert `reset` for one cycle. Supply exactly $k$ bits to `din`
on successive clocks, low bit first. The leading one is implicit.
Read `high` when `done` becomes true. The two outputs remain stable
until reset. There is no end-of-file input.

For $(k,B)=(1,1),(4,1),(4,4),(8,6),(12,8)$, Icarus Verilog 12
passed every input against ordinary integer arithmetic and
AIGER 1.9.9 converted the ASCII files. Run the broader truth-table
and bit-parallel checks with `python3 -B -I -S ../bands.py`.
