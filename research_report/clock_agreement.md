# Agreement of the two visit clocks and the multiplier test

[Guide](../guide/clock_agreement.md) · [Chapter 33](../lean/book/Chapter33.html) ·
[Research log](../research_directions/inverse-error-2026-12-15/README.md) ·
[Proof status](#verification-and-dependencies)

## Statements and conventions

Take the shortcut map $T$. At $y=T^n(x)$ put $h=h_n(x)$
for the number of odd inputs, $e=n-h$ for the number
of falls. A competing visit $T^s(v)=y$ has $a=h_s(v)$
rises. Allow the empty path and the start zero.

* **Win.** Our visit has the greatest multiplier
  $3^a/2^s$ among visits with $s\le n$. On a tie
  choose the smaller start. This is `¬Loss x n`.
* **Time.** The only visit with $v\le x$, $s\le n$
  is $(x,n)$ (`OwnRow`).
* **Rises.** The only visit with $v\le x$, $a\le h$
  is $(x,n)$ (`OddMinimum`). Time is unrestricted.
* **Both.** The same uniqueness holds when imposing
  $s\le n$ and $a\le h$ together (`BothMinimum`).

Time and Rises are different restrictions on competing
paths. In all three uniqueness tests another visit from
our own row counts as a competitor. The multiplier test
need not place a rise limit on a visitor arriving by $n$.
A visitor with more than $h$ rises would strictly beat us.
[Removing an extra prefix](multiplier_order.md#why-both-decisions-are-periodic)
would then give a witness with at most $h$ rises as well.

**Theorem (Lean, one native check).** For positive $x$
the four predicates are equivalent if **any one** of
the following bounds holds.
$$
             x<2^{20},\qquad n\le1024,\qquad e\le341 .
$$
The last two bounds have no restriction on the starting
integer. The third has no restriction on the number of
rises. No bound is asserted on when an arbitrary trajectory
will fall or when a disagreement would occur.

## The two directions of disagreement

We give a reusable criterion. Fix $M\ge2$ and suppose
for exponents through $L$ we have
$$
\begin{aligned}
  2^d<3^k&\implies 3^k\le M(3^k-2^d),\\
  3^k<2^d&\implies 3^k< M(2^d-3^k).
\end{aligned}
$$
Use $1\le d,k\le L$ for the first and $0\le k\le d\le L$,
$d>0$ for the second. These are `CoversGaps L M`
and `LastSource.GapThrough L M`. Require
$\min(n,3e+1)\le L$. This still holds on every prefix.

Uniqueness with Both passes to every prefix by appending
the rest of our path to a rival. It implies $T^i(x)>x$
at positive times through $n$ by using the empty visit.
Win passes to every prefix by [persistence of a loss](multiplier_order.md).
Write $P=3^h2^s$, $Q=3^a2^n$.

**Win to Rises.** If a different visit from $v\le x$
with $a\le h$ exists, then $Q<P$ including the tie rule.
By the [charge for the second visitor](visitor_sum.md#paying-for-a-second-visit),
keeping $v$ in the calculation gives
$$
                       Px+2^se\le Qv+Pe .
$$
At $e=0$ this is impossible. Otherwise $x<v+e$.
Also $P\le M(P-Q)$ by the first gap inequality.
Indeed if $P<2Q$, then $s<n$, $k=h-a\le2e+1$,
$d=n-s\le k+e$. Thus $x<Me$. The visitor takes
$s<2a\le2n$ steps by [the finite test](odd_visitors.md#one-representative-decides-strictness).
Uniqueness with Rises plus Win implies uniqueness
with Time, since a visitor arriving in time with
more rises defeats Win. Both follows too.

**Both to Win.** Suppose we lose for the first time at $n$.
Take a beating visit with $s\le n$ and $a\le h$.
By Both it has $v>x$, so the multiplier is strictly
larger. Every proper prefix has multiplier at least
one. In the coordinate $x+1$ the only additions are
on falls. Their total cost in units of the starting
coordinate is at most $e$, since each uses the
multiplier before that step. Therefore
$$
                      Q(v+1)\le P(x+1+e).
$$
In particular $v<x+e$ and $(Q-P)x<Pe$.
Here $2^{n-s}>3^{h-a}$, so again $d=n-s\le k+e$,
$k=h-a\le 2e+1$. Otherwise
$(3/2)^k\ge2^{e+1}$ is impossible. The second gap
bound gives $P<M(Q-P)$, hence $x<Me$.

**Local criterion (core Lean).** At each prefix we
can therefore use any one of the following checks.
Use the counts at that prefix.

1. The value is at most $x$.
2. The starting value satisfies $x\ge Me$.
3. For every $v$ with $|v-x|<e$ and every meeting
   with $s<2n$, $a\le h$, check $P\le Q$ if $v\le x$
   and $Q\le P$ if $v>x$.

The third condition is sufficient and may inspect
irrelevant visits on a row that has already lost.
At a positive return in the first condition all four
tests are false permanently. At time zero all pass.
The argument applies to the last prefix for Win to
Rises and to a first failure for Both to Win.
See [LocalVisitors](../lean/Collatz/LocalVisitors.lean),
particularly `winner_minimum`, `no_rival` and `tests_at`.
[VisitorGap](../lean/Collatz/VisitorGap.lean) contains
the common charge and handles exponents bounded by
either time or falls.

## From two numerical pairs to all starts

**Power bounds (core Lean).** Take $M=L=1024$.
The two factors $3^{359}/2^{569}$ and $2^{485}/3^{306}$
are each at least $1024/1023$. The determinant
$359\cdot485-306\cdot569=1$ gives the unique expression
$$
 (k,d)=(485k-306d)(359,569)+(359d-569k)(306,485).
$$
For $0<d<1054$ the coefficients cannot both be positive,
and at least one is positive. According to which one,
either $3^k/2^d$ or its reciprocal is a nonempty product
of the two factors. This proves both inequalities,
even for arbitrary $k\ge0$ in that range of $d$.
At the sum $(665,1054)$ we have
$2^{1054}<3^{665}<(1024/1023)2^{1054}$.
[TwoPowers](../lean/Collatz/TwoPowers.lean) uses kernel
reduction. Compare the use of the same near equality
for a [growth exponent](../lean/Collatz/WordGrowth.lean).
The argument is the elementary adjacent-fraction method.

**Finite reduction (core Lean).** For each $0<x<ML$
check the local criterion until a return at some
$1\le i\le L$. This settles all times for those rows.
For $x\ge ML$ we have $x\ge Me$ whenever
$\min(n,3e+1)\le L$, including at every preceding step.
These rows require no iteration. See `full_table`
and `three_tests` in [VisitorScan](../lean/Collatz/VisitorScan.lean).

**Finite input (native Lean).** The check succeeds for
the first $2^{20}$ rows with a budget of 256 steps.
Zero is included for convenience in the computation.
[VisitorNative](../lean/Collatz/VisitorNative.lean)
concludes `agree_ranges`. The [independent calculation](../research_directions/inverse-error-2026-12-15/visits.txt)
finds a longest return time of 183. Of 3,653,720 steps
including the final returns, 6,298 endpoints require
testing nearby rows. This second calculation confirms
the input and is unnecessary for the proof.

## Consequence for the odd map

**Theorem (Lean, same native input).** For all valuation
words through depth 646 the eventual and strict families
of [152](https://rstation.ai/problems/collatz/papers/152/v1)
and [167](https://rstation.ai/problems/collatz/papers/167/v1)
coincide. In particular $E_h=0$ for $0\le h\le646$ in
[the series of Chapter 32](visitor_sum.md). The equivalence
also holds at any depth if the word uses at most 341
extra divisions, at most 1,024 divisions in total or
has a representative below $2^{20}$.

For an eventual word use the least member of the
cylinder. It wins. For $h\le646$ rises its shortcut
length $n$ satisfies $2^n\le3^h\le3^{646}<2^{1025}$.
So the theorem gives uniqueness with the rise limit,
and the [one-member criterion](odd_visitors.md)
gives strictness. Other members above the first
period already satisfy it. See `no_exception` and
`cylinder_ranges`. Manuscript 167 proves a common
exponential rate and explicitly leaves equality of
the families unresolved. Its trajectory check through
depth twelve tests arithmetic conventions. Our finite
statement about equality covers every valuation word
in the indicated ranges. Global equality remains open.

## A general equivalence with periodicity

Use the notation of [the target shift](target_shifts.md).
At deadline $n$ and target $y$, let $A$ be the least
start of any visit, $p$ the greatest multiplier of any
visit, $B$ the least start attaining $p$ and
$D=\lfloor y/p\rfloor$. The inverse error here is
$\Delta_n(y)=D-A$. The letter $E_h$ in the previous
section refers to the fraction of exceptional odd classes.

**Theorem (core Lean).** For every $N$ the following
statements are equivalent.

1. At all deadlines $n\le N$ and every target $y\ge0$,
   $\Delta_n(y+3^n)=\Delta_n(y)$.
2. At all such deadlines and targets $A=B$.
3. At all such deadlines and all nonnegative starts
   Win is equivalent to Time.
4. At each such deadline $n$, Time has the same verdict
   at $x+2^n$ as at $x$, including the first period.

The first two statements are equivalent by the
earlier `excess_eq_iff`. Suppose $A=B$. At a visit
from $x$ of length $n$, Win implies $x=B$. If it wins,
no earlier visit from $x$ reaches that target, since
any nonempty loop has multiplier strictly less than
one. The latter follows by the shifted lower bound
and impossibility of a tie between $2^t$ and $3^a$
for $t>0$. Hence the visit satisfies Time. Conversely,
Time means $x=A$ with no earlier visit from $x$,
so a visit from $B$ attaining the maximal multiplier
has to be this one. Thus Win holds.

For the reverse implication choose the first visit
from $A$ at time $t$ and a maximizing visit from $B$
at time $s$. The visit from $A$ satisfies Time at
$t$ and hence wins there. The visit from $B$ wins
at $s$ and hence satisfies Time there. If $s\le t$,
the multiplier from $A$ is at least $p$, forcing
$B\le A$. If $t\le s$, a smaller $A$ would violate
Time at $s$. Thus $A=B$. The dates may differ a priori,
which is why the hypothesis covers all earlier deadlines.
See [SameSource](../lean/Collatz/SameSource.lean),
`same_source` and `power_period_iff`.

For the equivalence of 3 and 4, recall that Win depends
only on $x\bmod2^n$. It is also equivalent to Time at
every $x+j2^n$ with $j>0$, by [winner_copies](../lean/Collatz/RowWinner.lean).
Thus 3 implies 4, and 4 lets us include $j=0$ in the
comparison with the positive copies. The two statements
are equivalent separately at each fixed time. Any
disagreement of Win with Time at $x,n$ forces a strict
decrease in the error on the shift out of $y=T^n(x)$.
Its size is exactly $B-A$. This follows by comparing
$D-A$ before the shift with $D-B$ afterwards.

[PeriodLink](../lean/Collatz/PeriodLink.lean) proves
`binary_own_iff`, `binary_ternary`, `breaks_on_row` and
`period_jump`. For positive starts, `binary_odd_iff`
gives the separate binary criterion for Rises using
the eventual comparison. This last criterion excludes
zero. At zero one can spend arbitrarily long using
no rises.

## Which starting row creates the error?

**Theorem (Lean, same native input).** We have $A=B$
for every $n\le1024$ and every target, including zero.
Independently of time it also holds if $D<2^{20}$
or $A+85<2^{20}$. In these ranges $\Delta_n(y)$ is
exactly the tag of a [winning word](fall_charges.md)
from $A$ to $y$ of length at most $n$.
In particular the inverse error is periodic in the
target, with period $3^n$ starting at zero, for
each $n\le1024$. This is a period, with no assertion
of minimality.

Indeed the agreement for all $x>0$ extends to $x=0$
directly for Win and Time. Apply the equivalence above.
For the all-time result $A\le B\le D$, so a small $D$
allows us to use the same comparison at just the
two contributing starting values. If $A+85<2^{20}$,
the checked return on row $A$ forces its earliest visit
to precede that return. Hence $D\le A+\lfloor256/3\rfloor$.
Finally a maximizing visit with $s$ steps and $a$ rises
satisfies $D=\lfloor 2^s y/3^a\rfloor$ even when $s<n$.
The affine formula gives $D-A=\lfloor C/3^a\rfloor$.

**Corollary for heights.** In the table of starts
$0,\ldots,H-1$ and times through $n$, a target has
been visited exactly when $B<H$ provided $n\le1024$
or $H+85\le2^{20}$. Consequently for $k>0$ the running
maximum of the $k$-bit starts is the largest target
with $B<2^k$ if $n\le1024$ or $k\le19$, by
[the band theorem](../lean/Collatz/FirstBand.lean).
See [WholePeriod](../lean/Collatz/WholePeriod.lean).

One can carry the least attaining start along with
the best multiplier in the inverse recursion. This
says nothing about the computation being cheap.
Using $D$ instead of $B$ still permits errors, even
for a [record](recovery_rows.md). This is the
running maximum through time $n$ and need not give
the maximum in column $n$.

## Verification and dependencies

The general arguments, reduction and power comparison
are core Lean. The only compiled check is
`checked_million`. It adds a single axiom in the
[separate receipt](../lean/visitor_verification.txt).
The earlier asymptotic [summability theorem](visitor_sum.md)
has no such dependency. Neither the conjecture nor the
probabilistic construction of [Chapter 31](bounded_winners.md)
is an input.

From `lean/` with the pinned toolchain run

```sh
lake build Collatz.WholePeriod
lake env lean CheckVisitors.lean | diff -u visitor_verification.txt -
lake env leanchecker -v Collatz.LocalVisitors Collatz.TwoPowers Collatz.VisitorScan Collatz.SameSource Collatz.PeriodLink Collatz.VisitorNative Collatz.WholePeriod
cd ../research_directions/inverse-error-2026-12-15
python3 check_visits.py | diff -u visits.txt -
```

**Open question** Can $B>A$ ever occur? Equivalently,
does Win ever disagree with Time on the original row?
The first such disagreement must evade both local
bounds. A disagreement involving only the rise clock
is a separate possibility.
