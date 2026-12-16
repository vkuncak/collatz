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

## Two implementations of squaring

[Chapter 71](../../../lean/book/Chapter71.html) · [Proof and counts](../../../research_report/squaring_circuits.md)

For **streaming**, use the same pins and reset protocol as `power.py`.
Here `square.py` supports the shortcut only and $k\ge1$. Each join
refers to two modules. A pipeline register between them costs one
extra cycle. Choose `--block L` for a flattened design with up to
$L$ copies between registers. The first output bit occurs
$k+\lfloor(k-1)/L\rfloor$ cycles after the first input, counting
the first input cycle as zero.

~~~sh
python3 -B -I -S square.py 13 --hierarchy /tmp/chain.v --verilog /tmp/flat.v
iverilog -g2012 -Pbench.K=13 -Pbench.SLOW=0 -o /tmp/chain.vvp /tmp/chain.v bench.sv
vvp /tmp/chain.vvp
python3 -B -I -S square.py 1024 --block 4
~~~

Replace `chain.v` by `flat.v` to test the other implementation.
Both passed all inputs from 1 through 1,023 at powers 1, 2, 8, 13
in Icarus Verilog 12. For large powers request **only**
`--hierarchy` and keep the file as source. Elaboration would
instantiate the full circuit. To reproduce a count of 64 joins,
use `python3 -B -I -S square.py 18446744073709551616 --hierarchy /tmp/plan.v`.

For **all input wires at once**, use `batch.py` with $k\ge1$ and
`--inputs n` for $n\ge1$ (default $n=k$). The ASCII AIGER file has
no registers. Bit 0 comes first on both vectors. Zero is permitted.
For the one-bit variant, use exactly $k$ low bits and an implicit
leading one, just as with `height.py`.

~~~sh
python3 -B -I -S batch.py 32 --inputs 50
python3 -B -I -S batch.py 32 --inputs 50 --unroll
python3 -B -I -S batch.py 64 --threshold 41
python3 -B -I -S batch.py 8 --aag /tmp/b8.aag
python3 -B -I -S square_check.py
~~~

For the last design file, AIGER 1.9.9 on `10110000` and `11111111`
gives `0100000000000` and `0000010110011`, respectively. These
are the exact $T^8$ values 2 and 6,560, low bit first.

The script checks composition for both clocks through 8 steps per
copy and all prefixes of width at most 8. It checks the plans through
1,024, tests bits and exact pipeline timing up to 64 stages, checks
small multiplier circuits and all thresholds through 12, tests
both combinational implementations exhaustively for $n=k$ through
13 and includes unequal widths and seeded random inputs through 256.
These are separate from the proofs in Lean.

## Surviving through a deadline

[Chapter 76](../../../lean/book/Chapter76.html) ·
[Comparison](../../../research_report/survival_machines.md)

Use `watch.py` to decide whether any step through $k$ drops below
a start $X\ge2^k$. A high output means **no** drop. After generating
a design for $k$, use the printed number $s$ of relevant bits.
Depending on $k$, this is $k$ or $k-1$. No leading one or end marker
is needed. The AIG files use the same register order as generated
Verilog.

~~~sh
python3 -B -I -S watch.py 64 serial --aag /tmp/through64.aag
python3 -B -I -S watch.py 64 buffered
python3 -B -I -S watch.py 64 parities
python3 -B -I -S watch.py 64 parallel --aag /tmp/all64.aag
python3 -B -I -S watch_check.py
~~~

The `serial` and `buffered` interfaces receive bits of $X$
least significant first. The `parities` interface receives
$X\bmod2,T(X)\bmod2,\ldots$ instead. For all three give one
rising clock edge with `reset=1`, then $s$ with `reset=0`
and one bit on `din` per clock. Use `high` once `done`
goes high. Both outputs then hold until reset. The combinational
`parallel` design supplies input wires `x0` through
`x` followed by the index $s-1$, with `x0` least significant.
Its sole output is `high`. It has no clock, reset or delay
registers.

The script checks every input through 13 steps against arbitrary
precision iteration, then seeded inputs and paths on both sides of
possible first drops for 16, 31, 32, 48, 64, 65, 127 and 128.
The 256 and 1,024 rows only measure sizes. To test the clocked
exports with Icarus Verilog, including the unused sixth bit, run

~~~sh
for m in serial buffered parities; do
  p=0
  if [ "$m" = parities ]; then p=1; fi
  for k in 1 2 6 8; do
    python3 -B -I -S watch.py "$k" "$m" --verilog /tmp/watch.v
    iverilog -g2012 -Pwatch_bench.K="$k" -Pwatch_bench.PARITIES="$p" \
      -o /tmp/watch.sim /tmp/watch.v watch_bench.sv
    vvp /tmp/watch.sim
  done
done
~~~

All four AIGER exports at those widths also passed conversion with
`aigtoaig`. This checks the file format. Functional checks use
the original network and the independent Verilog testbench.
