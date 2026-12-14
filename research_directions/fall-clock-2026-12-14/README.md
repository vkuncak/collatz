# A height and a time for each fall count

[Guide](../../guide/fall_clock.md) · [Report](../../research_report/fall_clock.md) ·
[Lean inventory](../../lean/README.md#height-and-time-on-three-clocks) ·
[Exact output](peaks.txt)

Use $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd ones.
Compare all $k$-bit starts, including after a visit to one. The
[fixed-time question](../word-growth-2026-12-13/FIRST.md) takes the
largest entry of column $t$. Here we partition each row by its
falls. A fall is one step with an even input.

## Exact finite search with a small number of falls

Let $s_b(x)$ be the time **just before** fall $b+1$. Put
$S_b(k)=\max_x s_b(x)$ and $P_b(k)=\max_x T^{s_b(x)}(x)$.
To compute both when $0\le b\le k-3$, it suffices to try
$$
                         \sum_{j=0}^b\binom{k-1}{j}
$$
starts. This is a count of candidates, with arithmetic on large
integers still needed for each.

Indeed $2^k-1$ starts with $k$ rises, so $S_b(k)\ge k+b$.
By [the two-time rule](../../lean/Collatz/TwoTimes.lean) every
winner of either question has $s_b(x)\ge k-1$. Hence at most $b$
falls occurred during the first $k-1$ steps.

Every word of $k-1$ parities corresponds to exactly one number in
the band, by the parity coding of [Terras](https://doi.org/10.4064/aa-30-3-241-252)
and [Everett](https://doi.org/10.1016/0001-8708(77)90087-1).
Here is the explicit computation. Number the fall positions
$p_0<p_1<\cdots<p_{j-1}$ from zero. Clear denominators in the
[shifted affine identity](../../lean/Collatz/Coordinated.lean).
Each fall contributes $2^{p_i}$ times a power of three counting
the subsequent rises. Divide by the power of three for all rises,
a unit modulo $q=2^{k-1}$. There were $p_i-i$ rises before fall $i$.
This gives
$$
              x=q+\left(-1-\sum_i 2^{p_i}3^{i-p_i}\bmod q\right).
$$
The residue in parentheses is between zero and $q-1$. By
`Coordinated.word_iff` divisibility also suffices for every parity.
The program creates the subsets in increasing order, carrying
the partial sum. It evaluates the $b+1$ ticks with integer shifts,
never constructing the full list of shortcuts.

## Cross-checks [NoLean]

Run `python3 peaks.py | diff -u peaks.txt -` in this directory.
To compute another eligible pair run `python3 peaks.py --band 64 3`.
The search grows quickly with $b$. For every $k=3,\ldots,12$ and
every eligible $b$, a separate loop walks **all** starts one step
at a time. It checks the prefix filter and both optima. The same
unpruned comparison of optima runs at 17 bits for counts zero to
four. In a tie we prefer a greater time, then a larger start for
the height question. For the time question we prefer a greater
height, then a larger start.

| Bits | Falls already used | Candidates | Peak time | Last time | Highest value |
|---:|---:|---:|---:|---:|---:|
| 9 | 3 | 93 | 14 | 15 | 5,536 |
| 17 | 4 | 2,517 | 30 | 31 | 310,286,366 |
| 32 | 5 | 206,368 | 52 | 52 | 16,419,426,581,328,650 |
| 64 | 3 | 41,728 | 77 | 77 | 16,324,648,582,129,366,851,244,275,974,774 |

The 17-bit peak beats every previous peak column. Its source is
131071. The best height at step 31 with four falls is 275810102
from 77671. The nine-bit example, including the exact values of
$M$ at 14 and 15, is independently verified by kernel reduction
in `FallClock.nine_bits`. The general bounds have proofs in Lean.
The Python implementation and the larger rows have no Lean audit.

The last table in [peaks.txt](peaks.txt) compares $F^j$ on fixed
bands of indices by exhaustive shortcut simulation. The last two
columns give elapsed time and falls for the displayed witness. A
landing after reaching one is the next positive-time return to one.
The step from index 0 follows the quotient convention of
[the index map](../../lean/Collatz/Index.lean).

## Relation to earlier work

[Bařina](https://doi.org/10.1007/s11227-025-07337-0) batches runs
of each parity. See [the worker comparison](../certified-prefix-2026-12-12/BARINA.md).
The fall clock deliberately uses one even input per tick. This
makes the number of completed ticks a usable constraint on height
at a given time. The formula for a word recovers the one-fall
search and allows unrestricted fall positions in place of the
[earlier prescribed blocks](../coordinated-climbs-2026-12-13/README.md).
The clock comparison and the restriction on winning times are
the point of the present argument. We claim no priority for
batching, parity inversion or the notion of an orbit maximum.

## Terminal maxima through 28 bits [NoLean]

For each start reaching 1 let $t$ be the first shortcut time, $e$
the number of falls by then, and $a=t-2e$ the excess of rises over
falls. In [terminal.txt](terminal.txt) the defect
$2\max e+\max a-\max t$ is zero in every band through 28 bits.
This is equivalent to a common maximizing start for $e,a$.
The output gives the **least** witness for each maximum. These
least witnesses can differ even if a common witness exists.

[terminal.cpp](terminal.cpp) computes counts by walking to the first
smaller input and appending its known counts. It uses explicit
overflow and time guards. To replay the full run, use C++17 with
about 1 GiB free for the table.

```sh
c++ -O3 -std=c++17 terminal.cpp -o /tmp/collatz-terminal
/tmp/collatz-terminal 28 | diff -u terminal.txt -
python3 -B check_terminal.py
```

Without a parameter the C++ program stops at 18 bits. The
[second calculation](check_terminal.py) uses exact compressed
ticks with no suffix table. It checks every start through 16 bits,
all displayed witnesses and the shifted interval. The
[Lean examples](../../lean/Collatz/ClockExamples.lean) check the
five-bit maximum and the failure of simultaneous attainment in
$[325,650)$. The larger rows are evidence only.

[The residue estimate](RESIDUE.md) explains why, even if the two
maxima separate, the time can be recovered from the entry two
columns before the first column of ones. It identifies the external
delay input. The finite tables above do not use that input.

## One candidate per row and block

[The program](counter.py) takes whole rising runs, truncated at the
deadline. It compares the counter only at the end of each run,
since it is strictly increasing within a rise. It returns the
state for starting the next block and the earliest highest score
with its time and corresponding state. The latter state need not
be the maximum on that row. See [the band theorem](../../research_report/fall_clock.md#one-counter-for-all-bands).

```sh
python3 -B counter.py | diff -u counter.txt -
python3 -B counter.py --block 387 36
```

The default run also checks the pre-exit maxima on all positive
starts through 18 bits by direct shortcut steps and exact powers.
The separate Lean computation uses the integer counter.
[The output](counter.txt) counts strict increases of the running
height on a row before exit, summed across each band.

## Search by deadline

[records.py](records.py) implements [the prefix tests](../../research_report/fall_clock.md#a-list-for-all-later-records).
For the size alone it computes a constrained Pascal triangle.
To find the record, it carries the current value and its
multiplier numerator with each partial start. The last bit
places the row in the required band. From step $k$ only the
final $r$ steps are needed.

```sh
python3 -B records.py | diff -u records.txt -
python3 -B records.py --count 64 63
python3 -B records.py --search 64 9
```

The four fields for a search are the number of candidates, the
running maximum, its earliest time and the least start attaining
it then. The script compares the generator with an unpruned scan
for 180 small cases. It checks the large examples a second way
using inverse parity words without the positive-prefix filter,
and whole runs. The case at 17 bits and 36 extra
steps instead uses a complete scan for comparison.

[The output](records.txt) gives further examples with different
time budgets. The [Lean certificate](../../lean/Collatz/SixtyFour.lean)
checks the 64-bit, nine-extra-step maximum, its earliest time
and a witness. Minimality of the witness among ties and the
other large numerical examples are separate computations.
The [axiom output](../../lean/record64_verification.txt)
records the native dependency. See [the Lean commands](../../lean/README.md#checking-the-64-bit-record).

## Distinct states and first discoveries [NoLean]

```sh
python3 -B frontier.py | diff -u frontier.txt -
```

[The table](frontier.txt) starts with all $0\le x<2^k$ present.
Each layer keeps the smallest source for every unseen endpoint
and discards the other rows. An empty layer ends the search.
The first three counts after $k$ are the active words of length
$k-1$, the starts staying above the band for $k$ steps and the
surviving rows after merging at step $k$. Compare the
[proofs about the search](../../research_report/fall_clock.md#first-arrivals-above-a-band).

The script compares with all rows through ten bits for the shortcut
and at five and eight bits for the other two maps. It also recovers
the high values for both compressed maps directly from the shortcut
union for each of the four common cutoffs. An exhausted search or
landing budget raises an error. The stated finite values have no Lean
dependency and no Lean verification.

## Limits over many starting intervals

```sh
python3 -B profiles.py | diff -u profiles.txt -
```

For fixed time $t$ the [profile table](profiles.txt) lists
$A_t$, $6^t$ and the resulting number of distinct values per
start. The last two columns give the number per start of
different states at least $2N$ and $4N$ respectively, at
aligned cutoffs $N=q6^t$ with $q>0$. Only the displays use
floating point. The checks compare whole sets, including for
cutoffs divisible by $2^t$ alone. They run all rows for
several small multiples at each step through eight.

The [limit law](../../research_report/fall_clock.md#a-limit-law-for-the-union-of-growing-columns)
follows from the finite formulas and a separate uniform
bound for all later discoveries. Its Lean proof does not use
this table.
