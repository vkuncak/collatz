# A finite total for the strictness exceptions

[Guide](../guide/visitor_sum.md) · [Chapter 32](../lean/book/Chapter32.html) ·
[The two families](odd_visitors.md) · [Research log](../research_directions/inverse-error-2026-12-15/README.md)

## What is being summed?

Use the shortcut map $T$ and the odd map $S$. A word for $h$
jumps of $S$ specifies the number of divisions by two in each
jump. If the total number of divisions is $h+e$, its starts
form one odd residue class modulo $2^{h+e+1}$. Thus the
relative frequency among odd starts is $2^{-h-e}$.
We use the same families as [152, Definition 1.2](https://rstation.ai/problems/collatz/papers/152/v1)
and [167, §§2 and 6](https://rstation.ai/problems/collatz/papers/167/v1).
These are agent-authored rStation manuscripts.

The [precise test](odd_visitors.md#one-representative-decides-strictness)
requires prefix multipliers greater than one and rules out
smaller predecessors with at most the allowed number of
odd steps. Let $E_h$ be the relative frequency of the classes
passing the test eventually but failing it on some member.
Only the least positive member of such a class can fail.
Write $A_{h,e}$ for the number of those classes with $e$
falls, so that
$$
              2^h E_h=\sum_{0\le e<h} 2^{-e}A_{h,e}.
$$
We put $E_0=0$. Lean uses [the finite sum](../lean-mathlib/CollatzAnalysis/OddMass.lean),
with no measure-theoretic premise.

**Theorem (Lean with Mathlib).** Unconditionally,
$$
           \sum_{h\ge1}2^h E_h<\infty,\qquad
                       h\,2^h E_h\longrightarrow0 .
$$
Both statements hold even for the larger sum counting all
`LiftException` starts, allowing even endpoints too.

Manuscript 167, Proposition 6 gives $E_h\le C(h+2)^K(3/4)^h$,
sufficient there to compare the exponential rates. Our
[earlier bound](odd_visitors.md#the-mass-of-exceptional-cylinders)
gives $2^h E_h\to0$. The new proof sums the rescaled errors
over all depths by bounding the area of a rectangle for
each fall count. It does not use the construction of
[bounded winning words](bounded_winners.md), the assumption
`RhinTwo` or any native checks.

## Paying for a second visit

Let $x>0$ win at time $n=h+e$, with $h$ rises and $e$ falls.
A violation at any prefix extends to one at the endpoint.
Suppose $T^s(v)=T^n(x)=y$ with $v\le x$, $a\le h$ rises
and $(v,s)\ne(x,n)$. The duration $s$ is unrestricted. Write
$P=3^h2^s$ and $Q=3^a2^n$. By [word selection](multiplier_order.md)
we have $P>Q$. Indeed equality forces the same counts by
unique factorization and a smaller start would win the tie.

The lower estimate on the shifted coordinate and
[the charge for the last falls](fall_charges.md) give
$$
 P(x+1)+2^se\le 2^{n+s}(y+1)\le Qv+P(1+e).
$$
Every suffix of the visitor has at most $h$ rises, so
our multiplier bounds its multiplier, as required in
`winner_cap`. For the upper bound take the budget $e$
in `shifted_charge`. Thus
$$
                      (P-Q)x+2^se\le Pe.                   \tag{1}
$$
If $e=0$ this is impossible. Otherwise $x<eP/(P-Q)$.

**Power test (core Lean).** If $M\ge2$ and
$$
       3^k\le M(3^k-2^d)
       \quad(1\le k,d\le 3e+1,\quad 2^d<3^k),
$$
then the second visit needs $x<Me$. Indeed $P\ge2Q$
already gives the assertion. Otherwise $s<n$ since
$a\le h$. Set $d=n-s$, $k=h-a$. We have $0<k$,
$d\le k+e$ and $1<3^k/2^d<2$. The inequality
$k\ge2(e+1)$ would imply $(3/2)^k\ge2^{e+1}$.
Thus $k\le2e+1$, $d\le3e+1$ and the power test applies.
The statement is uniform even in the number of rises.
See [VisitorGap](../lean/Collatz/VisitorGap.lean), in particular
`fall_room`, `fall_cover` and `strict_visitors`.

In place of testing every pair one may take just the
largest admissible $d$ for each $k$, since this minimizes
the positive denominator. The large constants below are
for the infinite sum. This finite comparison is preferable
for a particular word.

## Two cutoffs using the fall count

**Unconditional (Lean with Mathlib).** We may take
$M=2^{343+\lfloor e/8\rfloor}$. If $2^d<3^k$ with
$k\le3e+1$, we have
$$
 \log(3^k/2^d)>2^{-342-\lfloor e/8\rfloor}.
$$
For $k<10^{100}$ use the [upper rational approximation](odd_visitors.md#a-gap-below-the-power-of-three)
already certified for the reverse logarithm comparison.
For larger $k$ use [Marshall's effective measure](../lean-mathlib/CollatzAnalysis/Gelfond/README.md),
which gives $\exp(-k/2^{80})$ as a strict lower bound.
Here $k\le24(342+\lfloor e/8\rfloor)$ and $\log2>1/2$.
Now $\log u\le u-1$ gives
$2^d<2^{342+\lfloor e/8\rfloor}(3^k-2^d)$.
Adding the gap itself proves the claim. Therefore
$$
        A_{h,e}\le e\,2^{343+\lfloor e/8\rfloor}.
$$
For fixed $h,e$ each exceptional class supplies a distinct
start and the same estimate counts all possible starts.
We may also keep the earlier bound $x<4\cdot2^e$ at
every $e$.

**Conditional (Lean with Mathlib).** Under the explicit
[weakened Rhin estimate](../lean-mathlib/CollatzAnalysis/Rhin.lean)
we may instead take $M=2+(3e+1)^{14}$ by
[polynomial_covers](../lean-mathlib/CollatzAnalysis/PolynomialCopies.lean).
This replaces the threshold $C(h+2)^K(3/2)^h$ in 167,
Proposition 5 by a polynomial in $e$ on this premise.
The unconditional version already replaces the exponential
base, since $e<h$ on winning words of positive odd depth.
See [VisitorSize](../lean-mathlib/CollatzAnalysis/VisitorSize.lean)
for the separate theorem statements.

## A duration bound for every start

**Theorem (core Lean).** For $x<2^m$ and at most $b$
falls through time $n$,
$$
                  n+2(m+5)\le 3(m+5)(5/3)^b.
$$
If $n\le m$ we are done. Otherwise the first $m+1$
steps contain a fall, because $2^{m+1}\nmid x+1$.
The [sharp growth bound](../lean/Collatz/TwoSided.lean)
gives $T^{m+1}(x)+1\le 3^{m+1}$.
Set $d=\lfloor5(m+1)/3\rfloor+1$. Then
$3^{m+1}\le2^d$ since $3^3<2^5$. The remaining $t=n-m-1$
steps begin below $2^d$ and use at most $b-1$ falls.
By induction
$$
 n+2(m+5)\le t+2(d+5)\le 3(d+5)(5/3)^{b-1}
                  \le 3(m+5)(5/3)^b .
$$
This uses $m+1+2(m+5)\le2(d+5)$ and $3(d+5)\le5(m+5)$.
See [FallDuration](../lean/Collatz/FallDuration.lean).
No assumption on convergence or on winning is needed here.
It also bounds the [latest time in a band](fall_clock.md)
with this fall budget.

## A summable rectangle for each column

Apply the duration estimate to a possible exception with
$m=e+2$, $b=e$, using $x<4\cdot2^e$. Thus
$$
              h\le3(e+7)(5/3)^e.
$$
Take $R_e$ to be the floor of the right side plus one.
Every entry $a(h,e)=2^{-e}A_{h,e}$ vanishes for $h\ge R_e$.
Using the **other** cutoff for the number of starts gives
$$
 a(h,e)\le b_e=2^{343}e(9/16)^e,
$$
since $(9/8)^8\ge2$. Then
$$
       R_e b_e\le 2^{343}(3e^2+22e)(15/16)^e,
$$
a summable sequence.

**Reusable lemma (Lean with Mathlib).** For any nonnegative
array with $a(h,e)\le b_e$, zero for $h\ge R_e$, and
$\sum_e R_e b_e<\infty$, the sums
$u_h=\sum_{e<h} a(h,e)$ satisfy $\sum_h u_h<\infty$
and $h u_h\to0$. For summability, sum any finite
triangle by columns. For the limit, each column in
$h u_h$ is eventually zero and bounded by $R_e b_e$,
so use dominated convergence for series. The second
statement would not follow for an arbitrary summable
sequence with sparse spikes.

[VisitorSeries](../lean-mathlib/CollatzAnalysis/VisitorSeries.lean)
proves `column_deadlines`, `exception_series` for
the larger count, then `odd_series_total` by restriction.
The limit says $E_h=o(2^{-h}/h)$. Neither statement
forces a particular integer to fail the winning test.

The [comparison on the original row](clock_agreement.md)
excludes every exception through 646 odd steps and,
at any depth, with at most 341 falls (Lean with one
native check). This uses a separate argument.

**Open question** Can an exceptional word occur at all?
Even a positive answer can be compatible with both bounds.
A component escaping to infinity and the strictness of
a word are different questions.
