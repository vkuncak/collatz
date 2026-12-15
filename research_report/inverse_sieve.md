# Many inverse paths in a forward convergence check

[Chapter 56](../lean/book/Chapter56.html) ·
[Machine section](../lean/book/Chapter01A.html) ·
[Guide](../guide/inverse_sieve.md) ·
[Lean queries](../lean/rivals_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#34-many-paths-to-a-single-state)

## A table by number of odd steps

For exact $T$ give a path of $s$ steps with $a$ odd inputs score
$75235a-47468s$. In this note $R_j(y)$ denotes the **greatest
score** of any path to $y$ using at most $j$ odd steps. Here the
subscript counts permitted odd inputs. The [residue](global_residue.md)
in the preceding note was a different quantity.

Every score is at most $27767j$ and the empty path gives zero.
Set $R_0=0$. For $j>0$, take the maximum of zero and all
$$
 27767-47468e+ R_{j-1}((2^{e+1}y-1)/3)
$$
where $e\ge0$, $47468e<27767j$ and $2^e y\equiv2\bmod3$.
This undoes exactly $e$ final halvings and the last odd
step. Every positive maximizer has such a last odd step.
The cutoff follows even if every remaining odd step earns
its full 27767. Conversely the maximizing choice supplies
a witness by extending a maximizing route for the smaller
table. The result is periodic modulo $3^j$ as a function of
$y$ because the inversion spends only one ternary digit.
See [InverseTable](../lean/Collatz/InverseTable.lean) and
[InverseReal](../lean/Collatz/InverseReal.lean).

## The comparison with a deadline

Let $y=T^t x$ and write $h$ for the odd count.
For $j\le h$ and $t<75235$,
$$
 R_j(y)>75235h-47468t
$$
iff a shorter path with at most $j$ odd inputs has
strictly greater multiplier. Indeed with $a\le h$ a
strict score gain forces $s<t$. For $s<t$, compare
$3^{h-a}$ with $2^{t-s}$ by the [integer test](drop_scores.md).
The coprime coefficients exclude a score tie at a positive
time difference smaller than 75235. A zero time difference
cannot give a better multiplier with $a\le h$.
The restriction matters when comparing scores. At
$(h-a,t-s)=(47468,75235)$ there is a score tie even
though the powers differ.

For $j=h$ we have exactly the [old multiplier test](../lean/Collatz/FreeTest.lean)
on all paths of length at most $t$, with ties allowed.
Any rival with more than $h$ odd steps by time $t$ has
a shorter suffix with exactly $h$ of them. This explains
how a table defined with **no deadline** can decide the
original time-bounded problem. See
[InversePass](../lean/Collatz/InversePass.lean).

## One binary address for many ternary lookups

Cut after $a$ steps with $h$ odd inputs and $y=T^a x$.
Write $h_i$ for the odd count on the next $i$ steps.
Use a **fresh** odd allowance after the cut. The score
required on entry to the next $b$ steps is
$$
    D_{j,b}(y)=\max_{0\le i\le b}
     \{ R_{\min(j,h_i)}(T^i y)+47468i-75235h_i \}.
$$
Time zero contributes zero. For an incoming score
$75235h-47468a\ge0$, this single comparison enforces
all the indicated inverse tests on the full path.

The fresh allowance makes $D$ depend only on $y\bmod2^b$.
A change by $2^b m$ adds $3^{h_i}2^{b-i}m$ to $T^i y$,
so all ternary queries agree. This restriction can miss
a profitable merger. It cannot discard a required check.
As in the [binary sieve](modular_screen.md), order the
lookup bits by $3^h u\bmod2^b$. Lifting $x$ by $2^a m$
advances the slot by $m$ from $3^{-h}y\bmod2^b$.
[InverseMask](../lean/Collatz/InverseMask.lean) proves the
locality and the rotated comparison. At $h_i=0$ the
table used is $R_0$ even if the low binary representative
happens to admit an odd predecessor.

## A smaller verification task

For $a+b\le447$ and $p\le75235$, to prove convergence
through $N$ it suffices to do so for $2^{16}\le x\le N$
that satisfy all three tests.

1. $R_p(x)=0$ at the start.
2. $R_{\min(j,h_t)}(T^t x)\le75235h_t-47468t$ at every
   time $0\le t\le a$, now counting from the start.
3. The incoming score at $a$ covers $D_{j,b}(T^a x)$.

A smallest counterexample would have to pass. At the
start, positive score gives an actual smaller predecessor.
Its length $s$ is below $75235p/47468$, within the
[certified range](drop_scores.md). At a later failure
we know that some rival has strictly greater multiplier.
If $x$ were the least start for that state by then, the
[gap argument](../lean/Collatz/GapContest.lean) with $C=400$
and $400t\le3x$ would preclude this. Thus there is a
smaller positive start with a common future. The proof
does not require that the maximizing rival be the smallest.
[InverseCertificate](../lean/Collatz/InverseCertificate.lean)
uses the earlier kernel verification below $2^{16}$.
There is no compiled check in the exact theorem.

## Seven odd steps versus eight

Take $x=81691+2^{20}m$, $m\ge0$. In 20 steps this gives
$124211+3^{13}m$ with 13 odd inputs. It is reached from
$77543+2^{12}3^5m$ in only 12 steps with 8 odd inputs.
The second start is smaller since $2^{12}3^5<2^{20}$.
On the base instance $R_8(x)=0$ and
$$
  R_7(124211)=27767<28695<32264=R_8(124211).
$$
For **all** the lifts the entry scores required for
20 steps are zero with seven odd inputs and 3569 with
eight. [InverseExample](../lean/Collatz/InverseExample.lean)
uses kernel arithmetic for the examples. In particular a
single check of an odd predecessor at the end misses this
saving.

## The unsigned condition

Let $x$ be the least nonterminating 64-bit start, if
one exists. It can be transient. Put $y=W_{64}^t x$,
$t\le125742$, and let $r$ count only unwrapped odd steps.
For every $j$ satisfying
$$
    2^{\lfloor27767j/47468\rfloor}y<2^{63}
$$
we have $R_j(y)\le75235r-47468t$. In particular $j=8$
works whenever $y<2^{59}$. The forward path may have
wrapped several times.

Take an exact maximizer from $v$ with length $s$ and $c$
odd inputs. Nonnegative score gives $47468(s-c)\le27767j$.
Reading backwards only inverses of even steps increase a
state. Every value is at most $2^{s-c}y$ so the path is
reproduced on the machine. It follows that $v\ge x$.
See [MachineRival](../lean/Collatz/MachineRival.lean).

Put $A=3\cdot2^{32}$. The two routes imply
$$
   3^c x\le2^s y,\qquad (A-t)2^t y\le A3^r x
$$
by the [unsigned allowance](machine_words.md).
For $c\le r$, a better score would give $s<t$ and
$100000\cdot3^{r-c}\le99999\cdot2^{t-s}$, contradicting
$100000t<A$. For $c>r$ we use $y>2^{32}$, so the space
requirement implies $j\le52$. Comparing first with the
empty path gives $47468t\le75235r$. Now $r<c\le j$
implies $t\le64424$ and $s\le125742$ with room to spare.
A better score gives
$200000\cdot2^{\max(0,s-t)}\le199999\cdot3^{c-r}$
by the other side of the gap or directly for $s\le t$.
This contradicts $200000t<A$. See
[MachineRaceBase](../lean/Collatz/MachineRaceBase.lean) and
[MachineExtra](../lean/Collatz/MachineExtra.lean).
The [dependency record](../lean/rivals_verification.txt)
includes the compiled check through $2^{32}$ for the
machine statements that need this floor.

## Comparison with earlier sieves

The preimage idea is standard. See [Roosendaal](https://www.ericr.nl/wondrous/techpage.html),
[Bařina, §3](https://doi.org/10.1007/s11227-025-07337-0)
and the [earlier comparison](../research_directions/certified-prefix-2026-12-12/BARINA.md).
[Angeltveit, §§2.2–2.4 and Definition 4.3](https://arxiv.org/abs/2602.10466)
already checks for internal meetings, discusses higher
powers of three and uses an incoming score and rotated
lookup. His implemented path-merging example uses one
odd predecessor. Our $R_j$ optimizes over **all** placements
of the intervening even steps. The allowance reset at a
binary cut makes it safe without an inherited ternary digit.
Compare the [discussion of incoming residues](../lean/book/statements.html#note-N13).

## Timings on the exact interval [NoLean]

Use $a=26,b=20$, all 64 lifts and the same initial
$1^k00$ merger in every run. Charge the build of the
common 11-step table and of all masks to each case.
The [code](../research_directions/inverse-error-2026-12-15/inverse.cpp)
checks for an actual strict drop on each surviving tail
by sampling. These are convergence workloads. The
extra sieves invalidate an interpretation as a count
of starts still waiting for a drop. The kernel calculation
through $2^{16}$ covers small starts independently.

| Internal $j$ | Initial $p$ | Prefix tests | Tails | Build ms | Total ms |
|---:|---:|:---:|---:|---:|---:|
| 0 | 2 | descent | 7,593,087 | 25.3 | 221.4 |
| 1 | 2 | all | 6,576,383 | 31.0 | 198.1 |
| 4 | 2 | all | 6,149,782 | 28.5 | 180.1 |
| 8 | 2 | descent | 6,747,053 | 28.8 | 197.8 |
| 8 | 2 | all | 5,570,347 | 28.7 | 174.8 |
| 8 | 8 | all | 5,382,477 | 32.6 | 173.3 |
| 12 | 2 | all | 5,441,346 | 48.1 | 200.2 |

These are separate medians of nine interleaved runs on
one AMD EPYC 9V74 thread with GCC 14.2.0. With $p=2$
the eight-step version removes 26.6% of tails and
reduces median time by 21.0% relative to $j=0$.
Against $j=1$ the time saving here is 11.7%. At $j=12$
a larger table offsets the extra pruning. With $j=8,p=2$
the extra persistent tables require 1,350,156 bytes
plus 1,048,576 temporary bytes, excluding allocator costs
and the common 16 KiB jump table. See the [complete data](../research_directions/inverse-error-2026-12-15/inverse_times.txt).
An independent Python enumerator compared 40 whole survivor
lists at small widths. The C++ execution is outside Lean.

For fixed table sizes this improves a constant. It
does not establish a practical verification through
$2^{64}$ and the timing says nothing about a cycle
in unsigned arithmetic.
