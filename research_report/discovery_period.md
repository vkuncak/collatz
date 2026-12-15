# The least period of the cost of covering all discoveries

[Guide](../guide/discovery_period.md) · [Chapter 42](../lean/book/Chapter42.html) ·
[The cost and its first periods](extra_rows.md)

Use rows $0\le x<N$ under the shortcut map $T$. At date
$t$ predict height $y$ if $D_t(y)<N$, where $D_t(y)$
is the floor of $y$ divided by the greatest $3^h/2^s$
over all visits to $y$ in $s\le t$ steps with $h$ rises.
Write $Q_n(N)$ for the least $b\ge0$ such that every
visit in the original table through time $n$ is predicted
by its own date at cutoff $N+b$. We ask how the cost
varies with $N$, holding $n$ fixed.

## Complete blocks and three further steps

**Theorem.** Let $N=2^r m$, $r\ge2$. For $t\le r+3$,
the height $y$ has been seen but is unpredicted at $t$
if and only if
$$
                   t=r+3,\qquad 8y=3^{r+2}m+1 .
$$
In particular $Q_{r+2}(N)=0$. At $r+3$ the cost is one
if $3^r m\equiv7\bmod8$ and zero otherwise. When a miss
occurs, $D_{r+3}(y)=N$ and the only visit by that date
comes from $N-1$ at $r+3$. We do not require $m$ odd.

**Proof.** For $i\le r$ the table consists of complete
blocks of size $2^i$. The [block ceiling](../lean/Collatz/WordTest.lean)
gives $2^i T^i(x)<N3^k$ when the visit has $k$ rises.
Thus this path predicts its endpoint. Now write
$z=T^r(x)<A=3^k m$ and take another $d\le3$ steps
with $h$ rises to $y$. Failure requires $2^d y\ge3^h A$.

The difference $2^d y-3^h(z+1)$ depends only on
$z\bmod 2^d$ by [the lift formula](../lean/Collatz/Lift.lean).
For $d=0,1,2$ it is negative. At $d=3$ the eight
values in order from residue zero are
$$
                     -1,-2,-1,-4,1,-2,1,-8 .
$$
So failure requires $z=A-1$ and the final residue
test must use $z\equiv4$ or $6\bmod8$. In these two
cases $h=1$ or 2 respectively. Thus
$$
           8y=3^H m+1,\qquad H=k+h,\quad 1\le H\le r+2 .
$$
See [LastThree](../lean/Collatz/LastThree.lean), `last_digits`,
`short_failure`, `three_only` and `two_more`.

For $H\le3$, $y<4m\le N$ is predicted already at time
zero. Otherwise put $a=H-2\ge2$. The equation implies
$3^a m\equiv7\bmod8$, so $m$ is odd. Row $2^a m-1$
reaches $y$ by $a$ rises, one fall and two more rises.
The [one-fall inverse](missed_runs.md#the-one-fall-inverse)
gives $D_{a+3}(y)=2^a m$. For $a<r$ this is a successful
prediction and it persists. For $a=r$ it is exactly the
miss claimed, with the unique visit guaranteed by that
same result. The cost increases by at most one per date.
See [SingleCutoff](../lean/Collatz/SingleCutoff.lean),
`eight_path`, `eight_smaller`, `eight_miss` and `eight_cost`.

## The full period for every horizon from five on

**Theorem.** For $n\le4$, $Q_n$ is identically zero.
For each $n\ge5$ the least positive eventual period of
both $Q_n$ and the single test $Q_n>0$ is exactly $2^n$.

**Proof.** Through time four use the [earlier contraction
check](../lean/Collatz/RowReturn.lean) restricted to four
steps and evaluate the maximum winning tag there. It
is zero. For $n\ge5$ the fact that $2^n$ is a period
eventually follows from [Chapter 40](extra_rows.md#a-period-for-every-table-past-the-first-block).
The core argument starts at $N\ge3^n$. Mathlib gives
$N\ge2^n$.

Write $n=r+3$. If a proposed eventual period $p$
is not divisible by $2^n$, some multiple of it is
$2^{r+2}u$ with $u$ odd. This multiple is again an
eventual period. Take $N=2^r m$ as large as needed
with $m\equiv7$ for $r$ even and $m\equiv5$ for
$r$ odd, modulo eight. The residue of $3^r m$ is
seven, so the cost is one. The shifted cutoff replaces
$m$ by $m+4u$, giving residue three and cost zero.
This rules out the period even for the binary question.
See [EveryPeriod](../lean/Collatz/EveryPeriod.lean),
`opposite_costs`, `zero_allowance_period`, `every_period`
and `first_four`. All the least eventual period results
here are core Lean proofs without native evaluation.

For $n=6$, $N=40+64j$ and $N+32$ have opposite
answers. At $N=64j$ and $N+32$ both costs are zero
(`six_steps`). Only arbitrarily late disagreements
are needed. The shift does not always switch the answer.

## What the period measures

The parity correspondence of
[Terras](https://doi.org/10.4064/aa-30-3-241-252)
makes the multiplier of a single length-$n$ path
periodic modulo $2^n$. The test here includes all
earlier dates and all competing paths to every height,
as in [the deadline comparison](multiplier_order.md#relation-to-earlier-work).
The shorter witness matters. For 56 rows, the estimate
from 55 alone at 71 is 56. But 27 predicts that height
at time five. For the complete table even the binary
answer retains the entire eventual period. This limits
rules that keep only an initial segment of the low bits
of $N$, without any complexity claim about full inputs.

**Open question** For a positive allowance $b$, does
the least eventual period of $Q_n>b$ remain $2^n$
at every horizon after its first failure on arbitrarily
large tables? [The first failure theorem](extra_rows.md#the-first-failure-of-an-allowance)
itself still applies. A different question is whether
one can remove the condition $N\ge2^n$ for periodicity
of the cost, which is linked to [the earliest visit
from a least source](extra_rows.md#a-period-for-every-table-past-the-first-block).
