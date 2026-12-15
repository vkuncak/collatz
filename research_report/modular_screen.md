# A modular screen for first drops

[Guide](../guide/modular_screen.md) · [Chapter 49](../lean/book/Chapter49.html) ·
[Experiment](../research_directions/inverse-error-2026-12-15/screen.cpp) ·
[Measurements](../research_directions/inverse-error-2026-12-15/screen_results.txt)

Use the shortcut $T$ and seek a first strictly smaller iterate
for every $2\le x\le2^k$. This suffices by strong induction.
We first determine which questions can be answered for **all**
higher bits. We then screen only the actual higher bits in the
finite interval. All the Lean theorems of this chapter use
at most the standard axioms. The C++ timings and bit packing
are separate experiments.

## What low bits can force

Fix a residue $r\bmod 2^d$, $0\le r<2^d$, and a positive
date $t\ge d$. Write $h_i$ for the odd count in the first
$i$ steps and $h=h_d$. Call a prefix growing if
$3^{h_i}>2^i$ for all $1\le i\le d$. A lift is $v=r+2^d m$,
$m\ge0$. It waits through $t$ if $T^i v\ge v$ for $0\le i\le t$.

1. If the prefix is not growing, all sufficiently large lifts
   drop by $d$. For $2\le d\le447$ every lift at least two
   does so by the [kernel counter theorem](drop_scores.md).
2. If the prefix grows and $3^h>2^t$, all lifts wait through
   $t$. This is also necessary for all lifts to wait.
3. If the prefix grows and $3^h<2^t$, both outcomes occur
   at arbitrarily large lifts. Conversely, these are exactly
   the classes admitting both outcomes arbitrarily high.

For a contraction at $i$, the shifted word bound
$2^i(T^i v+1)\le3^{h_i}v+3^i$ forces a strict drop when
$v>3^i$. Conversely, a growing word cannot drop. All lifts
keep the same first $d$ parities. To continue a growing
prefix, append all rises or all falls. Both continuations
can be prescribed at arbitrarily large lifts, and all falls
give the smallest final multiplier. Positive powers of two
cannot equal powers of three. This proves the alternatives.
See [DropClasses](../lean/Collatz/DropClasses.lean).

## Which later dates can occur

For $t>d$, $t>1$, arbitrarily high lifts have their
**first** drop at exactly $t$ if and only if the given
prefix grows and some integer $H\ge h$ satisfies
$$
                    2^{t-1}<3^H<2^t .
$$
Necessity follows by taking a witness above $3^t$.
The total odd count must satisfy both inequalities,
since the previous count was no larger. For sufficiency,
append $H-h$ rises and fill the remaining slots with falls.
There is room since $3^h\ge2^d$ and $3^H<2^t$. The
multiplier first falls below one at $t$, and every sufficiently
high lift following this prescription drops there. See
[DropDates](../lean/Collatz/DropDates.lean). At $t=1$
the exceptional pair is $(H,t)=(0,1)$.

## The example at 64 bits

There are [27,542,195,013,871,668](drop_scores.md) low parts
waiting after 64 steps. Of these exactly 757,930,439,168,126
force waiting through 73. The other 26,784,264,574,703,542
allow both outcomes arbitrarily high. Indeed
$3^{46}<2^{73}<3^{47}$, so the forcing test is at most
17 even inputs. The same cutoff occurs in the
[record count](../lean/Collatz/RecordCount.lean) with
parameter 47, since $3^{17}2^{47}<3^{47}<3^{18}2^{47}$.
[Forced64](../lean/Collatz/Forced64.lean) proves the
identification and both counts in the kernel.

These are statements about the possible extensions. Counting
the actual 64-bit starts still waiting at 73 requires resolving
the **particular** choice $m=0$ in the mixed classes.

## One cyclic lookup and a smaller representation

Split the starting interval as $x=r+2^a m$, with $r<2^a$
and $m<2^c$. Put $h=h_a(r)$ and $y=T^a r$. The state at
the split is $y+3^h m$. Assume that the prefix grows.
For fixed $a,h,B$, precompute the bit
$$
 V_{a,h,B}(u)=
 [\ \forall\,1\le j\le B,\quad
   3^{h+h_j(3^h u\bmod2^B)}>2^{a+j}\ ] .
$$
The next $B$ parities only depend on the state modulo
$2^B$. Thus lift $m$ survives through $a+B$ exactly
when entry $(q+m)\bmod2^B$ is set, where
$q=3^{-h}y\bmod2^B$. The multiplier criterion is exact
for first drops at $2\le a+B\le447$ by the kernel proof.
This ordering of the table is [Angeltveit's, §4.1](https://arxiv.org/abs/2602.10466).
A block of 64 lifts takes bits from at most two adjacent
64-bit words when $B\ge6$, with circular wraparound.
[ModScreen](../lean/Collatz/ModScreen.lean) proves the
lookup using an inverse constructed one bit at a time.

**Factor the lookup.** Put $B=d+b$, $u=r'+2^d q'$,
$0\le r'<2^d$, and $z=3^h r'$. The first $d$ comparisons
are common to every $q'$. If one fails the answer is always zero.
Otherwise set $j=h+h_d(z)$. If $3^j>2^{a+B}$ the answer
is always one. For the remaining positions use
$$
 V_{a+d,j,b}\big((3^{-j}T^d z+q')\bmod2^b\big).
$$
Indeed the lift at that split has displacement $3^j q'$.
The offset must retain the carry through the first $d$
steps. Reducing $z$ to just $d$ bits for that computation
would incorrectly discard it. The implementation uses the low
$B$ bits. The identity is [SplitScreen.compact_eq](../lean/Collatz/SplitScreen.lean)
in the namespace `Collatz.DropScan`.

For one $h$, store a classification plus at most $b$ bits
of offset and $\lceil\log_2(d+1)\rceil$ bits of additional
odd count per low index. The second-level tables take at
most $(d+1)2^b$ bits. They can be shared across different
$h$ with the same cumulative count. For a balanced split
the exponential factor is $2^{\lceil B/2\rceil}$ up to a
polynomial in $B$, with some decoding per requested bit.
For a faster alternative, store two masks per group of low
indices, one for the forced ones and one for undecided
positions. Pack just the bits for those undecided positions
at each high index. This keeps the full exponential worst
case but allows a word-wide deposit instruction.

Finally [ScreenDeadline](../lean/Collatz/ScreenDeadline.lean)
proves that for $D\ge a+B$ and $2\le a+B\le447$, checking for
a drop by $D$ on the surviving lifts alone is equivalent to
a deadline of $D$ throughout $2\le x\le2^{a+c}$.
The upper endpoint is even. This theorem specifies the sieve.
It does not validate the C++ execution.

## A bounded comparison in C++

The [benchmark](../research_directions/inverse-error-2026-12-15/bench.py)
uses $k=32,a=26,c=6,B=20$ on one thread. Every version
starts from $3\bmod4$, splits low bits and stops descending
the tree when a prefix contracts. Above a surviving branch
the same tail routine checks for an actual strict drop,
sampling every 11 steps with the same 16 KiB jump table.
The routine aborts on exhaustion or an arithmetic guard failure.
It need not identify the exact first drop. The earlier
[Lean check](drop_scan.md) also certifies a sharp deadline
and all-time height, a larger task.

| Version | Extra lookup payload in bytes | Tail calls | Median ms |
|---|---:|---:|---:|
| No lookahead | 0 | 66,391,936 | 853.5 |
| Direct bitmap | 1,310,720 | 16,477,799 | 374.2 |
| Packed undecided bits | 533,984 | 16,477,799 | 409.7 |
| Two-level lookup | 10,498 | 16,477,799 | 455.0 |

The extra payload counts the stored arrays, excluding stack,
allocation overhead and temporary construction space. Times
include the screen build. They exclude the common jump table
setup. Medians of five runs on an AMD EPYC 9V74, GCC 14.2.0
with BMI2. The direct and packed versions use $b=6$, the
two-level lookup $b=11$. The direct version also uses
the two-part calculation to **build** the table. It is the
fastest here. The two-level version saves a factor of about
125 in stored screen bytes while roughly halving total time
relative to no screen. The original streaming algorithm has
no large lookup array to begin with.

With the same two extra sieves applied to each version,
tail calls fall from 30,317,235 to 7,593,087. Median times
in table order are 418.8, 209.9, 234.5 and 247.7 ms.
The sieves are the initial $1^j00$ merger and the starting
residue tests $2\bmod3$ and $4\bmod9$. See the
[comparison with Bařina and Hercher](../research_directions/certified-prefix-2026-12-12/BARINA.md).
The implementation does not use internal mod-3 path merging,
so it needs no inherited ternary state at the split.
Bařina's small dictionary of aligned masks is a different
compression based on recurring patterns. These measurements
compare implementations of our bounded test only.

See the [commands and checks](../research_directions/inverse-error-2026-12-15/README.md#24-modular-screening-and-first-drop-dates).
There is no justified extrapolation of these timings to a Lean
proof through $2^{64}$. For fixed block sizes the change is
a constant-factor saving. A different algorithm is needed
to avoid producing one bit for each surviving start.

## The cost of the survivors

[Georgoulopoulos (2026), Algorithm 1 and §V](https://doi.org/10.1109/ACCESS.2026.3749972)
uses both the slope and the value at the smallest positive
quotient to test a residue $r$ of $x=2^K q+r$ for $q\ge1$.
A strict drop at a fixed step for every such $q$ requires
slope at most $2^K$ and a strict inequality at $q=1$.
Equality of slopes is impossible at positive time.
The first block $q=0$ needs separate justification. Our
[coefficient comparison](drop_scores.md) covers it for
$x\ge2$ and the deadlines used here.

For a finite sample of odd starts with finite first-drop
times $g(x)$, the fraction of single steps still needed
when skipping exactly the starts dropping within $K$ is
$$
 \frac{\sum_{g(x)>K}g(x)}{\sum_x g(x)} .
$$
This assumes the survivors restart at the original input.
For a jump that already did the first $K$ steps, use
$g(x)-K$ in the numerator and include the cost of the
jump separately. This distinction matters for a memory
budget. In the reported samples at $K=8$ the table
removes about 85 percent of odd starts while saving
only about half of the steps. Such empirical ratios
need not transfer to a different starting band or to
the [wrapping loop](machine_words.md).
