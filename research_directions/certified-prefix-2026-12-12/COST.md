# Why the verified cutoffs differ by 49 bits

The two cutoffs measure completed work. The $2^{22}$ theorem was
a short experiment in proof by kernel reduction. [Barina 2025](https://doi.org/10.1007/s11227-025-07337-0)
reports $2^{71}$ after a distributed computation. Neither cutoff
is a measured limit of a programming language.

## Hold the mathematical sieve fixed

[`Prefix.sieve 400 22`](../../lean/Collatz/PrefixMerge.lean) tests the
interval with a first-run merger, a binary tree, the initial mod-9
sieve and bounded continuation. A [checked 64-bit C++ control](bench_prefix_merge.cpp)
uses the same recursion and counts work. It visits 172,529 nodes and
takes 624,891 extra shortcut steps on 42,395 positive tails. Its
largest intermediate fits the checked arithmetic in this experiment.
Wider intervals need independent overflow handling.

| Measurement | Time for $2^{22}$ | What is timed |
|---|---:|---|
| [Previous kernel proof](../../lean/prefix_merge_verification.txt) | 87 s | Entire module build, dependencies already present |
| [`native_decide`](../../lean/CheckPrefixNative.lean), ordinary imports | 331.8 ms | Median of five tactic calls in fresh processes |
| Same tactic with generated C compiled and loaded | 9.44 ms | Same timer, same proposition |
| Single-threaded C++ control | 1.77 ms | Median of 51 runs, one warm-up, counters included |

[Measurements](timings.txt) use Lean 4.37.0-rc1 and GCC 14.2.0 on
an AMD EPYC 9V74 virtual machine. The tactic timer excludes program
start, imports, construction of the shared library and printing.
The 87 s figure includes other work, so the ratio to that row
cannot isolate reduction cost. Within the two tactic rows the measured
ratio is about 35. The compiled tactic takes about 5.3 times as long
as the control here. These are small, cached measurements, subject
to variation. No new convergence range was tested.

The [Lean implementation](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Meta/Native.lean)
adds an axiom for the computed equality. The optional example prints
that dependency. The original `checked22` uses `decide +kernel`
and still has no axioms. Neither production proof imports the benchmark.

## Where the remaining throughput comes from

In [Barina's Tables 8 and 9](https://doi.org/10.1007/s11227-025-07337-0)
one work unit covers $2^{40}$ consecutive starts, including all those
discarded without walking a tail. Even the baseline already groups
odd and even runs using trailing zeros and a table of powers of three.
The runs also compute a checksum and a maximum.

| Worker | Baseline seconds | After binary sieve | With shared classes | With ternary sieve |
|---|---:|---:|---:|---:|
| Threadripper 2990WX core | 5,643.9640 | 949.9505 | 320.4502 | 220.0285 |
| GeForce RTX 2080 Ti | 12.8870 | 5.0535 | omitted | 4.2248 |

The paper uses 34 low bits and mod 9 on the CPU, 24 and mod 3 on
the GPU. Grouping lifts of a class benefits the CPU. A GPU gains
from keeping many lanes doing similar work. [The mask comparison](BARINA.md)
uses separate pinned files and does not identify which later mask
ran during the published measurements. The paper's within-worker
speedups of $25.65$ and $3.05$ are more informative about algorithms
than cross-machine timings.

The optimized rates are about $5.00\cdot10^9$ and $2.60\cdot10^{11}$
covered starts/s. The compiled Lean tactic covers about $4.45\cdot10^8$
per second here. The GPU covers roughly 585 times that rate in its
own test. Neither the width of the starts nor the work per start
is held fixed across these tests.

The remaining scale is easiest to see in work units. Covering
$[0,2^{71})$ takes $2^{31}$ units of size $2^{40}$. At 4.2248 seconds
each, this would take about **287.5 GPU-years**. The analogous
$2^{64}$ budget is **2.25 GPU-years**. These are rate equivalents
at one published speed. The project actually reports 12,395 CPU-years
and 159 GPU-years across heterogeneous machines (§4). The two
resource totals are in different units.

For perspective, using the compiled tactic time as a reference,
the 49-bit gap decomposes arithmetically as

$$
2^{49}=
\underbrace{\frac{2^{40}/4.2248}{2^{22}/0.009435626}}_{\text{coverage rate}}
\cdot
\underbrace{\frac{2^{31}\,4.2248}{0.009435626}}_{\text{equivalent time}}.
$$

This accounting identity does not forecast a large Lean run. Changes
in surviving density, limb widths, parallelism and lookahead all matter.
The [lower bound](BARINA.md#how-many-starts-still-need-work) counts
survivors of specified tests after 64 steps. It is compatible with
fast grouped processing of those survivors.

## What to try next

[Angeltveit, §§3–4](https://arxiv.org/abs/2602.10466v1) groups the last
unknown input bits and looks beyond them with a precomputed bit vector.
That changes how many candidates need an individual continuation.
At the boundary a suffix of halvings needs the preceding odd-step
history to infer a residue modulo three. The author's [code correction](https://github.com/vigleik0/collatz/commit/414cf394bedfd7739afd2430988b77bb0687fff5)
describes false exclusions from an assumption about this incoming
state. Any implementation should carry the state or prove it has
been overwritten. The preprint timings have not been used above.

For a short experiment with an existing build, from `lean/` run
`python3 ../research_directions/certified-prefix-2026-12-12/time_prefix.py`
on Linux with the pinned toolchain, GCC and `nm` available. The
[driver](time_prefix.py) times out individual commands and never
rebuilds the kernel proof. It builds a temporary shared library
from the already generated C sources with `leanc -O3 -DLEAN_EXPORTING`
and checks that the sieve symbol is exported before loading it.
