# A uniform upper bound and a characterization of near equality

[Chapter 29](../lean/book/Chapter29.html) ·
[Guide](../guide/error_law.md) ·
[Finite calculations](error_sweep.md) ·
[Research log](../research_directions/inverse-error-2026-12-15/README.md)

Fix the shortcut map. For a target $y$ and deadline $n$,
let $x=a_n(y)$ be the least nonnegative start reaching $y$
in at most $n$ steps. Let $p=P_n(y)/2^n$ be the largest
multiplier $3^h/2^s$ over visits to $y$ by $n$ from
arbitrary starts, including the empty visit. Define
$$
 E_n(y)=\lfloor y/p\rfloor-x,\qquad F_n=\max_{y\ge0} E_n(y).
$$
We use this subscripted notation only for the maximum error.

## An upper bound at every target

**Theorem (Lean with Mathlib).** With natural logarithms,
$$
                \limsup_{n\to\infty}\frac{F_n}{n}
                 \le c=\frac{1}{6\ln3}=0.1517065\ldots .
$$
More precisely for each $\varepsilon>0$ we have
$E_n(y)\le(c+\varepsilon)n$ for all sufficiently large
$n$ and **all** $y$. This is unconditional. We retain the
losses in the proof for the two-sided result below. See
[ErrorLaw](../lean-mathlib/CollatzAnalysis/ErrorLaw.lean)
(`uniform_inverse_error`) and
[WorstGrowth](../lean-mathlib/CollatzAnalysis/WorstGrowth.lean)
(`worst_rate`).

## A finite maximum and a fixed starting value

**Theorem (core Lean).** $F_n$ is attained in $[0,3^n)$,
by [reduction of the target](target_shifts.md).
[WorstRow](../lean/Collatz/WorstRow.lean) defines the first
maximizer and the maximum (`worstTarget`, `worstError`).
If $y$ is reached by time $n$ from $v$, then
$$
 \lfloor y/p\rfloor\le
 \lfloor 10\max(v,3\cdot 2^{499})/9\rfloor.
$$
This is the estimate behind the [fixed list of rivals](rival_ranges.md),
followed by monotonicity in the deadline. In particular for
fixed $v$ the error along its orbit is bounded. Combining this
with [uniform relative accuracy](recovery_rows.md) for large $x$
gives, for each integer $r>0$, a constant $K_r$ such that
$rE_n(y)\le x+K_r$ at every $n,y$. Hence if $E_n(y)\ge b n$
for fixed $b>0$ along deadlines going to infinity, $x/n\to\infty$.
See `error_source` and `linear_needs_rows`.

## A charge at every position

**Identity (Lean).** On a path of length $s$ put $h_i$ equal to
the number of odd inputs in the first $i$ steps, $M_i=3^{h_i}/2^i$,
and $q=M_s/p$. With $X_i=T^i(x)$ the common form of the two
branches is
$$
 4X_{i+1}+1=\frac{M_{i+1}}{M_i}(4X_i+2).
$$
Put $r_i=q/M_i$, the ratio of the remaining multiplier to
the best one. Every suffix, including the empty one, reaches
$y$ by $n$ so $0<r_i\le1$. Multiplying by $r_{i+1}$ and
summing telescopically gives
$$
 \frac{4y+1}{p}=q(4x+1)+\sum_{i=0}^{s-1}r_i .
$$
At the least start, with $u=\{y/p\}$, the fractional part,
$$
 4E_n(y)=\sum_{i<s}r_i-4(1-q)x+q-1/p-4u .
$$
The final three terms together lie between $-5$ and $1$.
This applies even to a path losing the multiplier test.
See [QuarterStep](../lean/Collatz/QuarterStep.lean) and
[WholeWeights](../lean-mathlib/CollatzAnalysis/WholeWeights.lean).
The core identity is integral. The real-valued comparison
retains the loss $4(1-q)x$ and bounds the rounding terms.

## The best possible weights

**Lemma (Lean with Mathlib).** Define $\alpha=\log_3 2$,
$\theta=-\log_3 q$ and
$$
 f_i=\{\theta-i\alpha\},\qquad R_n(\theta)=\sum_{i<n}3^{-f_i}.
$$
Since $r_i=3^{-(\theta-i\alpha+h_i)}\le1$, the count $h_i$
is at least $\lceil i\alpha-\theta\rceil$. At equality the
weight is $3^{-f_i}$. Otherwise $r_i\le1/3$ and the shortfall
is at least $2/9$. This is the loss of a whole factor of three
multiplying a number greater than $1/3$. See
[TurnGap](../lean-mathlib/CollatzAnalysis/TurnGap.lean)
(`tight_count` and `pay_short`).

## Averaging over the circle

**Lemma (Lean with Mathlib).** Uniformly in the real phase,
$$
             R_n(\theta)=\frac{2n}{3\ln3}+o(n).
$$
This is the familiar irrational rotation average. Here is a
direct proof with a finite bound. Choose shifts $i,j$ so
$\delta=\{-j\alpha\}-\{-i\alpha\}$ is positive and small.
Distinct fractional parts follow from uniqueness of powers
of two and three. Pigeonhole gives the shifts in either order.
Write $a=3^\delta$. For $u=f_{m+i}$, $v=f_{m+j}=\{u+\delta\}$,
$$
 \frac23(u+\delta-v)
 \le a3^{-v}-3^{-u}\le
 \frac{2a}3(u+\delta-v).
$$
There is equality at zero without a wrap. At a wrap the
central term is $2\cdot3^{-u}$ and $1-\delta\le u<1$.
On summing over $m<n$, replacing either shifted sum of
values in $[0,1]$ by the unshifted sum costs at most the
corresponding shift. Using
$\delta\ln3\le a-1\le a\delta\ln3$ gives
$$
 \left|R_n(\theta)-\frac{2n}{3\ln3}\right|
 \le (a-1)n+\frac{2a(i+j)}{\delta\ln3}.
$$
This is `finite_turns` in [TurnMean](../lean-mathlib/CollatzAnalysis/TurnMean.lean)
using [NearTurns](../lean-mathlib/CollatzAnalysis/NearTurns.lean).
Let $n$ tend to infinity for fixed shifts, then make $\delta$
arbitrarily small. The error estimate follows by summing the
weight bound and dividing by four.

## When is the rate attained?

**Theorem (Lean with Mathlib).** Take any deadlines tending
to infinity, arbitrary targets and, for each, **any** visit
from the least start in $s\le n$ steps. Put
$$
  J=\#\{0\le i<s:h_i\ne\lceil i\alpha-\theta\rceil\},\qquad
  L=4(1-q)x+\frac29 J+\frac{n-s}{3}.
$$
Then
$$
 4E_n(y)+L\le 1+R_n(\theta),
 \qquad R_n(\theta)\le 4E_n(y)+\frac92L+5 .
$$
Each omitted term costs between $1/3$ and one, each defective
prefix between $2/9$ and one. Combine these facts with the
charge identity. Thus $E_n(y)/n\to c$ **if and only if**
$L/n\to0$. Equivalently, all three nonnegative costs in $L$
are $o(n)$. See `error_wave` in TurnGap, and `wave_error`
and `shape_iff` in [ErrorShape](../lean-mathlib/CollatzAnalysis/ErrorShape.lean).

## What the greedy words achieve

**Theorem (Lean).** A ballot word with $1\le M_i<3$ on
every proper prefix is exactly the greedy word $g_n$ or
the variant $w_n$ forcing a rise at the last step.
The prefix counts through $n-1$ are forced. At the last
step a permissible fall gives $g_n$ and a rise gives $w_n$.
See [TightWord](../lean/Collatz/TightWord.lean).

**Theorem (Lean with Mathlib).** For both words, the tag
$\lfloor A\rfloor$ divided by $n$ tends to $c$. Indeed, in
the coordinate identity divide by the path's own multiplier,
irrespective of rivals. Every proper prefix has the largest
permitted weight at phase zero, so
$$
                4A=R_n(0)+1-1/M_n .
$$
Here $A=C/3^{h_n}$ as in [the order comparison](fall_charges.md).
On any sequence of deadlines tending to infinity at which
either word wins, $F_n/n\to c$ by [large copies](one_binary.md)
and the unconditional upper bound. See `low_limit`, `last_limit`
and `tight_along`. Existence of such an infinite subsequence
is not an assumption of the upper bound.

## Prior work and scope

The coordinate is the integer restriction of the factorization
for [the trigonometric extension](sections/complex_extensions.tex)
studied by [Chamberland](https://chamberland.math.grinnell.edu/papers/3x_1996.pdf).
The [ordered-offset estimate](sections/arithmetic_approximation.tex)
and [Gurwell, Theorem 6.4](https://doi.org/10.5281/zenodo.22022716)
already use rotations to estimate corrections. The latter
comparison is for the first contraction. Here the shift depends
on a competitor. Comparing **every suffix** with the best multiplier
at the target introduces the phase needed even for a non-ballot
path. The uniform estimate and its converse concern errors in
rows. They give no first return for a fixed input.

**Open question** Is the leading constant for the actual
worst error $c$? We know the [exact finite formula](error_sweep.md).
The [bounded multiplier construction](bounded_winners.md)
[NoLean] gives a positive lower rate with other words. Its
constant leaves the comparison with $c$ open.
