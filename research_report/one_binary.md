# A single binary copy detects the winning word

[Guide](../guide/one_binary.md) ·
[Chapter 25](../lean/book/Chapter25.html) ·
[Moving the target](target_shifts.md) ·
[Complete periods](fixed_copies.md)

For the shortcut map $T$, let $W(x,n)$ mean that no path
reaching $T^n(x)$ by time $n$ has a larger multiplier
$3^h/2^s$, or the same multiplier and a smaller start.
This is `¬Multiplier.Loss x n` by `loss_iff_deadline`.
It only depends on the low $n$ bits of $x$.

Let $A(x,n)$ say that $x$ is the least start reaching
$T^n(x)$ by the deadline (`LeastBy`). Let $R(x,n)$ say the
entry $(x,n)$ is the only occurrence of its value among
$0\le v\le x$, $0\le s\le n$ (`OwnRow`). Thus $R$ includes
a time condition. In particular $R$ implies $A$.

## One binary period

**Theorem (Lean).** For all $x,n\ge0$ put $u=x+2^n$.
Then
$$
              W(x,n)\iff A(u,n)\iff R(u,n).
$$
Equivalently $W,A,R$ agree for every start at least $2^n$,
even when the starting interval ends inside a period. In
this range $A$ and $R$ are periodic in the start. All
prefixes of a winning row are first in the same table.

**Forward direction.** Let $h$ count odd inputs along the
word. Moving the start to $u$ adds $3^h$ to the endpoint.
A rival on the translated path in $s\le n$ steps has
$a\le h$ odd inputs, since otherwise the translated word loses.
Lower its start by $L=2^s3^{h-a}$ to $v$. At equal multiplier
we have $L=2^n$, equal time, and $v\ge x$. At lower multiplier
$L>2^n$. Since the difference is divisible by $2^s$, it
exceeds $\lfloor s/3\rfloor$. The
[bound on the estimate](target_shifts.md#one-period-suffices)
gives $x\le D_n(T^nx)\le v+\lfloor s/3\rfloor$ and hence
$v+L>u$. This proves $R(u,n)$.
See [RowWinner](../lean/Collatz/RowWinner.lean),
`lift_distance` and `winner_lift`.

## How the converse uses a power gap

**Lemma (Lean).** Suppose $3^k<C(2^d-3^k)$ for every
$3^k<2^d$ with $1\le d\le n$ (`LastSource.GapThrough`).
Then $A(x,n)$ implies $W(x,n)$ provided $Cn\le3x$.

The minimum property passes to prefixes by appending the
common suffix. At a first loss at $i\le n$ all earlier
profiles agree with the actual multipliers. The odd-step
charge through the last step therefore gives
$$
      3\cdot2^i T^i(x)\le 3^h(3x+h).
$$
Here $h$ counts the odd steps through time $i$. Take a
defeating path of length $s\le i$ with $a\le h$ odd steps
and origin $v\ge x$. The [finite word test](multiplier_order.md)
allows this restriction. With $P=3^h2^s$ and $Q=3^a2^i$
we have $P<Q$, since a tie would need a smaller start.
The nonnegative affine correction for the rival now gives
$$
   3x(Q-P)\le hP\le iP .
$$
But $P<C(Q-P)$ by the gap at $d=i-s$ and $k=h-a$,
so $3x<Ci$, a contradiction.

For $x\ge2^n$, [BinaryMinimum](../lean-mathlib/CollatzAnalysis/BinaryMinimum.lean)
supplies $C$ with $Cn\le3\cdot2^n$ for every $n$.
A kernel check works below 12, a Farey certificate with
$C=1024$ through 2500, and `Suffix.long_gap` with
$C=2^{\lfloor n/2\rfloor}$ thereafter. The last step uses
[Marshall's formal estimate](../lean-mathlib/CollatzAnalysis/Gelfond/README.md).
This completes the converse. There is no stopping-time
premise, computational record or unproved logarithm
inequality in `binary_minimum` or `binary_copy`.

**Smaller starts (Lean, conditional).** With the additional
hypothesis `RhinTwo`, $n\ge2$ and $3x\ge(2+n^{14})n$
also suffice for $W,A,R$ to agree. Use the two signs of
the power comparison. For the direction from $W$, an earlier
arrival from at most $x$ would give $3xH\le B(3x+n)$,
where $H=3^h$ and $B$ is the previous profile in the same
units. The reverse gap gives $B<H\le(2+n^{14})(H-B)$,
a contradiction. If the minimum arrives at time $n$ itself
it is at least $x-\lfloor n/3\rfloor$, hence large enough
for the converse with $C=1+n^{14}$. Uniqueness of winners
finishes the proof. See [GapContest](../lean/Collatz/GapContest.lean),
`least_wins`, `winner_with_gaps` and `polynomial_minimum`
in the Mathlib module.

## Least starts arriving before the deadline

**Theorem (Lean).** If the least start $x=a_n(y)$ is
at least $2^n$, every visit to $y$ from $x$ by the deadline
maximizes the multiplier. Such visits have a single date.
To test whether $b_n=a_n$ for all targets it therefore
suffices to check $y=T^s(x)$ with $x<2^n$ and $s\le n$,
retaining only starts that really are minimal by $n$.

If the visit is at $s\le n$, it wins through $s$ by
the converse. A better competitor in $t>s$ steps would
have more rises $a>h$. Set $P=3^h2^t$, $Q=3^a2^s$.
The same charge estimate gives $3x(Q-P)\le sP$.
But $Q-P$ is divisible by $3^h2^s$, so $P\le2^{t-s}(Q-P)$.
Now $s2^{t-s}\le2^n$, a contradiction. Equal multipliers
force equal dates. See [LaterScore](../lean/Collatz/LaterScore.lean)
and `early_minimum`, `early_first` and `check_first_starts`.
The conditional smaller threshold works here too by the
opposite power gap (`early_polynomial`).

**All deadlines for small minima [NoLean].** For $1\le x\le2^{22}$
the [forward check](../research_directions/rival-ranges-2026-12-14/minima.py)
found no disagreement at **any** target for which $x$
is minimal, at any deadline. Here is why this search is finite.

1. Follow $x$ to the first value below $x$ or a repeat.
   A visit after a drop cannot have $x$ minimal. After a repeat
   all values have appeared earlier and a completed positive
   loop has multiplier below one by the affine formula.
2. For a visit at $s$ a strictly better maximizing start
   $v>x$ must satisfy $v\le D_n(y)\le x+\lfloor s/3\rfloor$,
   regardless of the deadline $n\ge s$. Follow each such
   $v$ until a repeat or a drop below **$x$** for the same
   reason. A dropped value would itself give a smaller start.
3. Compare all common targets in the two lists by integer
   multiplication. The check deliberately allows comparisons
   where an untested smaller start could make $x$ ineligible.

The [run](../research_directions/rival-ranges-2026-12-14/minima.txt)
checked 14,630,289 visits on the original paths, 2,908,618
rivals and 289 eligible meetings. Eleven tied on multiplier.
None gave the larger start a better multiplier.
This is evidence about small minima. No general implication
from a finite computation is used.

## The original-deadline visitor count

[Manuscript 207/v1, §1 and its corollary](https://rstation.ai/problems/collatz/papers/207/v1)
already studies the number $V_{n,0}(x+2^n)$ of distinct
positive starts below $x+2^n$ reaching its time-$n$ value
by that deadline. It includes visits at time zero.
It gives the following boundedness criterion.

**Corollary (Lean).** All shortcut trajectories are bounded
if and only if for every positive integer $x$ the list of
these visitors is nonempty at some $n\ge1$.
In each escaping component some fixed positive $x$ has
an empty list at every deadline.

The core proof avoids power gaps. A nonempty list at $n$
implies loss there by `winner_lift`. If the word loses at
$k$ and $n\ge3k$, then
$$
       T^k(x+2^n)=T^k(x)+3^{h_k}2^{n-k}\ge3^k .
$$
If the shifted row were minimal at $n$ it would be
minimal at $k$. The [target theorem](target_shifts.md)
would make the row a winner at $k$, impossible since it
has the same low bits as $x$. Now apply `word_criterion`
and `word_component`. [OneBinary](../lean/Collatz/OneBinary.lean)
includes the positive-integer formulation `bounded_visitors`.
Zero cannot witness a hit at a positive target.

**Pointwise refinement (Lean).** The list is nonempty
**exactly** at the dates where the word loses. Consequently
nonemptiness persists to every later date for the same $x$,
and the first such date agrees with the word rejection time.
The counts themselves may decrease. At $x=6$ they fall
from three to two from step 2 to step 3 (`visitor_fall`).
For $x=27$ nonemptiness begins exactly at step 59.
See `shift_loss_exact`, `shift_loss_later`, `shift_wait` and
`first_at_27`. We have not formalized the growth rates of
visitor counts in 207. Its criterion and ours here concern
boundedness, which still allows nontrivial cycles.

The [comparison on the original row](clock_agreement.md)
now proves agreement through 1,024 steps for **all** starts
and at every deadline for $0<x<2^{20}$, with one native
Lean check. Agreement leaves the first loss time open.

**Open question** Can a word win while its least binary
representative fails to minimize the start? All larger
representatives now give the same answer. Compare the
[strict and asymptotic odd-map tests](multiplier_order.md#relation-to-earlier-work),
which allow different clocks on the visiting path.
