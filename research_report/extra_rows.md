# Exact maxima and the cost of covering every discovery

[Guide](../guide/extra_rows.md) · [Chapter 40](../lean/book/Chapter40.html) ·
[Why extra rows matter](component_thresholds.md)

Use the $N$ rows $0\le x<N$ and the shortcut map $T$.
For a height $y$ let $A_t(y)$ be its least source by
time $t$, allowing any source. Let $p_t(y)$ be the maximum
of $3^h/2^s$ among visits of length $s\le t$ with $h$
rises. Put $D_t(y)=\lfloor y/p_t(y)\rfloor$. A visit
in the table means $A_t(y)<N$. Its prediction means
$D_t(y)<N$, which implies the former. Throughout, a
record is a new strict **running** maximum.

## The exact column maximum

**Theorem.** For $q=\lfloor N/2^t\rfloor\ge1$,
$$
 \max_{x<N}T^t(x) = \max_{x<N,\,i\le t} T^i(x)
 =3^t q-1 .
$$
Only $2^t q-1$ wins in column $t$. This is also the
common value of $A_t$ and $D_t$ for the displayed peak.
Two consecutive such maxima at $t,t+1$ coincide exactly
when $q=3$. For $2^t\le N<2^{t+1}$ the running maximum
stays at $3^t-1$ through $t+1$.

**Proof.** The all-rise paths are exactly the starts
one below multiples of $2^t$. The largest such start
yields the stated height. For $t>0$, every other path
ends strictly below $3^{t-1}(q+1)$ by applying the
[block ceiling](../lean/Collatz/WordTest.lean) up
to $2^t(q+1)$. This is at most $3^tq-1$. Comparing
successive complete block counts gives monotonicity and
the equality case. The least start of the peak by $t$
is the displayed winner, since any visit by $i\le t$ obeys
$3^tq\le(3/2)^i(x+1)$. Its all-rise multiplier
is optimal. Finally there is no all-rise path of length
$t+1$ in a single incomplete block, so the block ceiling
there gives the last assertion. See
[CompleteClimbs](../lean/Collatz/CompleteClimbs.lean),
`column_winner`, `complete_peak`, `peak_inverse`,
`peak_step` and `first_incomplete`.

## The least enlargement at the original dates

Define
$$
 Q_n(N)=\max\left(\{0\}\cup
    \{D_t(T^t(x))+1-N:x<N,\ t\le n\}\right).
$$
Then $Q_n(N)\le b$ iff for each $t\le n$ every height
seen by that date in the original table is predicted
by then at cutoff $N+b$. Indeed predictions persist.
Thus checking each first visit suffices. Extra predictions
in the enlarged table are allowed.

For fixed $N$, this cost is nondecreasing in $n$,
grows by at most one per step, is at most $\lfloor n/4\rfloor$
and eventually stabilizes. For a new step extend a
predicting path. Halving preserves its normalized cost
and an odd step can increase it by at most $1/3$ when
starting from a best multiplier, which is at least one.
Stabilization follows from the earlier uniform bound
for a fixed table. The **total** size $N+Q_n(N)$ is
nondecreasing in $N$. See [ExtraRows](../lean/Collatz/ExtraRows.lean)
and `extra_step` in [LeastCostPeriod](../lean/Collatz/LeastCostPeriod.lean).

## A period for every table past the first block

For every $N$, $Q_n(N+2^n)\le Q_n(N)$, with equality
for $N\ge2^n$. Thus the second block $2^n\le N<2^{n+1}$
determines all later costs. A cost above $b$ occurs
arbitrarily far out iff it occurs in this block.

**Proof.** A winning path has the best multiplier
among all paths to its endpoint by its date. Every such
test and its excess $D_t(T^t(x))-x$ repeat on replacing
$x$ by $x+2^n$, since $2^t$ divides $2^n$. For $N\ge2^n$
it suffices to test these winners. Indeed take the earliest visit from the least
source by the date in question. If it occurs at $i$,
all starts below $2^i$ are already covered at that
cutoff. Above it, the binary minimum theorem gives
a winning path. After a shift the new initial
block needs no extra rows at all. Thus testing the
shifted table is equivalent to testing only winners
in the original. See [CutoffPeriod](../lean/Collatz/CutoffPeriod.lean)
for the reduction and [CutoffWidth](../lean-mathlib/CollatzAnalysis/CutoffWidth.lean)
for the unconditional results `cutoff_decreases`, `cutoff_period`
and `finite_level`. The core proof alone gives equality
starting at $3^n$. A sufficient condition for equality
even on the initial block is that every earliest visit
from a least source wins (`zero_shift`).

## The first failure of an allowance

Write `OftenOver` for the occurrence of $Q_n(N)>b$
at arbitrarily large $N$. This is equivalent to a
[winning word](error_law.md) of length at most $n$
with tag greater than $b$. The tag is the difference
between the estimated start and the actual start on a
winning path. For one implication take $N\ge3^n$ and
use the winner criterion above. Conversely translate a
winning path forward in whole blocks of rows and stop
the table just after the translated start.

**Theorem.** Suppose $n$ is the first horizon with
this property (`FirstExcess n b`). Then $2^n$ is the
least positive eventual period of both $Q_n(N)>b$ and
$Q_n(N)$ as functions of $N$. The first horizons
increase strictly with the allowances whenever they exist.

**Proof.** Take an arbitrarily late transition from
false at $x$ to true at $x+1$. Such transitions exist
because arbitrarily large powers of two have cost zero.
The only cell that can fail is row $x$ at time $n$.
Every earlier date is covered by minimality of $n$
once $x$ is large enough. Every other row was already
covered. The last input must be odd, as an even last
step preserves a successful prediction. A period not
divisible by $2^n$ has a multiple equal to an odd
multiple of $2^{n-1}$. Translating by it preserves
the transition while flipping the parity of the
last input, a contradiction. Strict ordering follows
from the one-row bound on each time increment.
See `FirstExcess.least` and `FirstExcess.smaller` in
[LeastCostPeriod](../lean/Collatz/LeastCostPeriod.lean).

## How large can the separation be?

* **Kernel proof.** At $N=352\,581\,544\,991\,740+j2^{51}$,
  $j\ge1$, every record through time 51 has $D=A<N$.
  Yet $Q_{51}(N)=8$. The last row is a translate of
  the winning 51-step witness. The contraction check
  through 51 bounds the cost from above for *all*
  tables. Seven extra rows first fail arbitrarily
  far out at 51. See `eight_no_records_lost` and
  `period_eight` in [CostLevels](../lean/Collatz/CostLevels.lean).
* **Finite results with native checks.** Each allowance
  from 0 through 1,242 has a distinct first failure
  through 8,192. For 1,242 the first is 8,190 and the
  test has least eventual period $2^{8190}$. See
  [CostNative](../lean/Collatz/CostNative.lean),
  `periods8192`, `last_pair`, `first1243` and `period8190`.
  The [compiler assumptions](../lean/order_verification.txt)
  are separate from the core results.
* **Uniform statement, written input [NoLean].**
  Given `BoundedWinners K`, each $n$ admits
  $2^n\le N\le 2^{n+1}$ with every record correct
  and $Q_n(N)\ge\lfloor n/(4K)\rfloor$. For the
  same table the last row gives a miss at each date
  from $4K$ through $n$. Each allowance $b$ first
  fails arbitrarily far out between $4(b+1)$ and
  $4K(b+1)$. Lean proves these implications in
  `capped_separation` and `capped_first`. Existence
  of the cap uses the [written argument](bounded_winners.md#proof-status).

## Relation to previous work

The parity correspondence of
[Terras](https://doi.org/10.4064/aa-30-3-241-252)
explains the length of a parity block. The
[competition in manuscript 207](https://rstation.ai/problems/collatz/papers/207/v1)
concerns paths to a fixed target. Here both the target
and the winner can change with the cutoff. The new
comparison within this project concerns the least
allowance covering an entire table by the original
dates and which of its periods are necessary. It does
not imply a lower bound on evaluation time.

**Answered in [the next chapter](missed_runs.md).** The
inverse test can miss arbitrarily many consecutive
records starting at the first possible date $k+2$ for
$2^k\le N<2^{k+1}$. A single high endpoint test on
the final row detects the whole run for lengths of
three or more.

**Further result.** [Every deadline from five on](discovery_period.md)
requires its full period for the cost and for the zero allowance.
The first failure argument above remains useful for the positive
allowances.
