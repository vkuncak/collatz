# One joint winner or many reversals

[Guide](../guide/shared_dates.md) · [Chapter 35](../lean/book/Chapter35.html) ·
[Prior result](escape_windows.md) · [Research log](../research_directions/inverse-error-2026-12-15/README.md)

We keep the shortcut map $T$. A visit of length $i$ from $z$
is **first on its own row** if it is the unique visit to
$T^i(z)$ from starts at most $z$ in at most $i$ steps.
It **wins** if its multiplier $3^{h_i(z)}/2^i$ is greatest
among all visits by $i$, with ties awarded to the smaller
start. Here $h_i$ counts odd inputs. A **joint winner**
passes both tests at every time.

## The alternatives in a single band

**Theorem (core Lean).** Suppose $x<2^k$ escapes and
$40d+642\le k$. Put $r=2^d$. At least one of the following
holds in the component of $x$.

1. Some $z\in[2^k,2^{k+1})$ is a joint winner.
2. There are $r$ pairs in that band with
   $z_1<v_1<z_2<v_2<\cdots<z_r<v_r$.
   Each $z_j$ is always first among starts at most $z_j$
   and eventually loses the multiplier test. Each $v_j$
   wins the multiplier test forever. At any meeting $v_j$
   gets there at least $d+5$ steps sooner than $z_j$.

In particular, at $d=\lfloor(k-642)/40\rfloor$ the second
alternative requires at least a constant times $(2^k)^{1/40}$
different pairs. A reversal refers to the tests on $z_j$.
The theorem leaves open whether $v_j$ also wins both.
It gives a disjunction. It need not exclude either case.
See `every_band` in [SlidingEdge](../lean/Collatz/SlidingEdge.lean).

## A gap in starts and a lead in time

First take one finite visit from $z>0$ that is first on
its own row. Let it reach $y$ at date $i$. Let $v$ be a
maximizing source by date $i$ with visit length $s$. We
have $z\le v$. Write
$$
       P=3^{h_i(z)},\qquad Q=2^{i-s}3^{h_s(v)}\ge P.
$$
For $z\ge 2^k$ and $40d+642\le k$, the
[estimate on the additions](recovery_rows.md)
gives $G=2^{d+5}$ with
$$
        (G-1)Qv\le (G-1)2^i y\le GPz .
$$
Indeed, at $m=8(d+16)$ the constants of that estimate
satisfy $A=3\cdot32^m\le 2z$, $B=3712\cdot29^m$,
$GB<A$. The bound on the contributions of the additions
applies to the **actual** path, since this path is first
among the rows through $z$.

**Theorem (core Lean).** Cancelling in two different
ways gives
$$
           G(v-z)\le v,\qquad G(Q-P)\le Q .
$$
Moreover if $s<i$ and the power gap condition
$$
   3^j<2^t\implies 3^j<C(2^t-3^j)
         \quad (0<t\le L,\ 0\le j\le t)
$$
holds with $C<G$, then $i-s>L$. To see this, suppose
$t=i-s\le L$. Cancel the smaller power of three.
If $h_i(z)\ge h_s(v)$, use $j=h_i(z)-h_s(v)$.
The inequality $3^j\le 2^t$ is strict by parity and
forces $j<t$. If $h_i(z)<h_s(v)$, the case $j=0$
suffices. We conclude $P<C(Q-P)$, contradicting
$G(Q-P)\le Q$. Taking $C=2^L$ always works by integrality.
Use $L=d+4$ for the elementary bound.
[CloseLead](../lean/Collatz/CloseLead.lean) proves
`two_gaps`, `ScaledVisit.lead`, `scale_at_bits` and
`elementary_lead`. The lead can be short compared with
the total times, so a bound involving only the lead
is useful here.

## Varying the cutoff

Set $A_0=2^k$, $S=A_0/(8r)$, an integer. Take
$m_j=A_0+jS$ and $N_j=\lfloor3m_j/2\rfloor$ for
$0\le j<r$. Apply [the permanent pair theorem](escape_windows.md#two-permanent-winners-near-a-cutoff)
at each $m_j$. Since $m_j<9A_0/8$, both rows lie in
$[A_0,2A_0)$.

If there is no joint winner in this band, at every
cutoff the two rows differ. We have $z_j<N_j\le v_j$.
The preferred visit at a suitable common height has
strictly shorter duration and strictly greater multiplier,
since two powers of distinct primes cannot give a tie
at different dates. This witnesses a loss by $z_j$.
By the previous inequalities
$$
       32r(v_j-z_j)\le v_j<2A_0,\qquad
       2(v_j-z_j)<S .
$$
Consecutive $N_j$ differ by at least $S$. Hence
$v_j<z_{j+1}$. This proves the dichotomy. See
[PairedRows](../lean/Collatz/PairedRows.lean),
especially `WindowPair.choice` and `Reversal.fixed`,
and [the subdivision proof](../lean/Collatz/SlidingEdge.lean).
The count uses disjoint intervals of **starts**.
It never assumes disjoint trajectories.

## Common heights and the failure of periodicity

**Theorem (core Lean).** For a family in the second
alternative with leads strictly exceeding $L$, there
are fixed offsets
$$
      0<a_1,\qquad a_j+L<b_j,\qquad b_j<a_{j+1}
                \quad(j<r)
$$
where the middle inequality holds for every pair.
At every sufficiently late date $n$, for $y=T^n(x)$
the visits from $z_j$ and $v_j$ arrive at $y$ at dates
$i_j=n-a_j$ and $s_j=n-b_j$ respectively. The actual
least source at $i_j$ is $z_j$, and the preferred
source at $s_j$ is $v_j$. At every $i_j$,
$$
       \Delta_{i_j}(y+3^{i_j})<\Delta_{i_j}(y)
$$
for the [inverse error](clock_agreement.md#a-general-equivalence-with-periodicity)
$\Delta_i(y)=\lfloor y/p_i(y)\rfloor-A_i(y)$, where
$p_i$ is the greatest multiplier and $A_i$ the least
actual source.

**Proof.** The offsets are unique since an escaping
row never repeats. Append steps from a common state.
The start $z_1$ beats $x$ on time, since it is always
first against all smaller starts. Similarly $z_{j+1}$
beats $v_j$ on time. This proves the ordering, even if
the paths share many steps. After the finitely many
meetings and losses, each $z_j$ is first on its own row
and still loses the multiplier test. Apply `breaks_on_row`.
See `Reversals.dates` in
[SharedDates](../lean/Collatz/SharedDates.lean).
We assert preference of $v_j$ at $s_j$. A later deadline
$i_j$ may introduce other competitors.

**Corollary.** If along some unbounded sequence of $n$
only a bounded number of deadlines $i\le n$ break the
ternary period at $T^n(x)$, and $x$ escapes, its component
has a joint winner in every sufficiently large bit length.
Indeed choose $d$ with $2^d$ larger than this bound.
See `FewBreaks` and `few_breaks_force_joint`. The
hypothesis is pointwise. A density bound on the set
of targets does not supply it.

## Stronger leads and assumptions

The [Mathlib comparison](../lean-mathlib/CollatzAnalysis/LongLeads.lean)
combines the same dichotomy with three versions of the
power-gap input.

| Range of $d$ | Required time lead in the second alternative | Input |
| --- | --- | --- |
| Every $d\ge5$ | $>1300(d-5)$ | [Cofactor.distance](../lean-mathlib/CollatzAnalysis/Cofactor.lean) |
| Arbitrarily large $d$ | $>2^d$ | [Comparison.arbitrarily_good](../lean-mathlib/CollatzAnalysis/Accurate.lean) |
| Every $d\ge14$ | $>2^{\lfloor d/14\rfloor}$ | Explicit hypothesis `RhinTwo` |

All three rows keep $40d+642\le k$ and $2^d$ pairs.
For the second row choose $U$ arbitrarily large with
the gap bound through $U$ at cost $U+1$, then take
$d=\lfloor\log_2 U\rfloor$. The first two statements
need no external hypothesis. The third uses
[Rhin's estimate as in the earlier discussion](cycle_bound.md).
We do not infer the second bound for *all* $d$.

## Relation to the earlier tests

[207](https://rstation.ai/problems/collatz/papers/207/v1)
compares visitors at the original deadline and with extra
time, along lifted paths. Here we use ordinary starts,
many deadlines at one height, and the savings forced
by a strict multiplier advantage. We combine the earlier
one-sided power comparisons with the requirement that all
these paths share a component. The proof makes no claim
of priority for the power bounds.

**Open question** What controls the number of deadlines
that break the period at one target? Even a proof of
the corollary's hypothesis would still leave the possibility
of joint winners at every large bit length.

## Verification

The [core](../lean/fall_clock_verification.txt) and
[Mathlib](../lean-mathlib/clock_verification.txt) receipts
list the axiom checks. With the pinned toolchain, run

```sh
cd lean
lake build Collatz.SharedDates
lake env leanchecker -v Collatz.CloseLead Collatz.PairedRows Collatz.SlidingEdge Collatz.SharedDates
cd ../lean-mathlib
lake build CollatzAnalysis.LongLeads
lake env leanchecker -v CollatzAnalysis.LongLeads
```
