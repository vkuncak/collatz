# Affine coalescence and the residual Mersenne family

12 December 2026, continuing [PR #47](https://github.com/vkuncak/collatz/pull/47)
from main at `c8d95ce40461909dc6ffd09900d6669e8022cfe5`.
The [earlier calculation](../survivor-constraints-2026-12-12/GAPS.md)
compared $Z,Z+2,3Z-5$ through a fixed number of steps. We can now
follow the exponent difference and the affine offset for arbitrary time.
The argument applies directly at the top of the ascents, so it also
removes the original 59-step guard in the density result.

**Explicit comparison inside S.** [Theorems G–H](BRIDGE.md) give the
smaller start $p=(9x-103)/16$ for every designated expanding prefix,
at every repetition count. The comparison reduces to $Y,3Y+2$ at
the exit. Half the classes after any exact additional odd run merge
two steps later. On the other half the remaining pair is $k,9k+2$.
[Theorem I](GLOBAL.md) shows why this pair matters. Proving ordinary
orbit intersection for it for all positive $k$ is equivalent to
Collatz. [Checks and scope](CHECKS.md) explain the finite calculations.

**Individual Mersenne inputs.** [Theorems J and K](POINTWISE.md)
restrict repeated factors of the actual parity word and prove that
two high post-ascent paths meeting within linear time must agree at
equal tail clocks on their full binary class. This is a necessity
result and leaves existence open at individual exceptions.
[Theorem L](ALL_GAPS.md) constructs classes that delay **every**
smaller Mersenne comparison simultaneously, with unequal clocks
allowed. In particular the early gap search has no uniform constant
post-ascent deadline.

**Pointwise obstruction.** [Theorem F](DELAYS.md) rules out every
deadline depending only on the number of initial expanding returns
in the prescribed stress family. The proof includes arbitrary
incoming arms and arbitrarily long odd runs after the exit. A
smaller-$S$ merger can require at least logarithmic source time.

**Direct descent.** [Theorems D and E](DESCENT.md) resolve the report's
relative long-ascent test. For $h=\lfloor B/3\rfloor$ the fraction
without direct descent by $2B$ is exponentially small in $B$. The proof
combines a two-dimensional Subspace Theorem estimate with counts of
short blocks of parity digits. It extends to arbitrary fixed initial
ascent fractions strictly between zero and one.

**Coalescence.** [Theorem A](COALESCENCE.md) proves that $X$ and
$3^dX+b$ coalesce at equal shortcut time on a fraction
$1-O_{d,b}(n^{-1/2})$ of the full binary classes modulo $2^n$.
The equality is an identity on the class. The proof uses a recurrent
random walk for the exponent gap and a contraction estimate at its
returns. The statements below concern counts of actual integers.
They are unconditional and do not use any convergence verification.

## Theorem B. A fixed smaller Mersenne comparison

Write $N_L=2^L-1$. Fix $g\ge1$. In each of the following rows,
among $M$ consecutive values of the parameter with $L>g$, all except
$O_g(M/\sqrt{\log M})$ admit
$$
 T^{L+t}N_L=T^{L-g+t}N_{L-g},\quad
 0\le t\le\lfloor\log_2 M\rfloor,\quad 0<N_{L-g}<N_L. \tag{1}
$$

| Parameter | Exponent |
|---|---|
| $L$ | All integer $L>g$ |
| $r$ | $L=2\cdot3^r+1$, $r\ge0$ |
| $j$ | $r=4+2^{54}j$, $L=2\cdot3^r+1$, $j\ge0$ |

In particular **gap one alone suffices in natural density one** on
the [report's residual sequence](../../research_report/sections/limits_next_steps.tex).
A fixed finite list of gaps works simultaneously in density one.
This includes the complement of the earlier test, in relative density
one, even inside each one of its 170,254 remaining classes of $j$.
This last assertion follows by restricting a zero-density exception
set to any fixed positive-density progression.

**Proof.** The first $L$ odd steps give $3^L-1$. After the respective
ascents the pair, in increasing order of exponent, is
$$
 X=3^{L-g}-1,\qquad 3^gX+(3^g-1)=3^L-1 .
$$
Theorem A applies with $d=g,b=3^g-1$. We must justify sampling its
binary classes on these particular powers. For even $e>0$ one has
$v_2(3^e-1)=2+v_2(e)$ by successive squaring. For distinct
parameters $s,s'$ in each row below this gives
$$
 v_2(X_s-X_{s'})=m+v_2(s-s').
$$

| Row | Reparametrization | $m$ |
|---|---|---:|
| 1 | $L=2s+i$, $i=0,1$ fixed | 3 |
| 2 | $r=2s+i$, $i=0,1$ fixed | 6 |
| 3 | $s=j$ | 59 |

For the second and third rows use the valuation twice, first on
$L-L'=2(3^r-3^{r'})$, then on $X-X'$. In particular, for $n>m$ a
given binary class of $X$ fixes $s$ modulo $2^{n-m}$. For
$n=\lfloor\log_2 M\rfloor$ it occurs at most $2^{m+1}+1$ times
in the parameter interval on a fixed row and parity. Multiplying by
the bound for unsuccessful classes proves the assertion, absorbing
$n\le m$ into the constant. For row 3 one can also restart with $Z$
in the earlier lemma to avoid the large fixed factor for gaps 7 and 9,
at the cost of 59 extra steps. $\square$

For the first $M$ parameters, apart from $O(\log M)$ initial terms
we have $(3/2)^L>2^{\lfloor\log_2 M\rfloor}$. Thus the original orbit
has stayed strictly above its start through the meeting, even allowing
all the post-ascent steps to be halvings. This certificate does not
require direct descent.

## Theorem C. Uniformity in ascent length inside the sufficient set

Let $h\ge10$, $x=2^h a-1$, $a>0$, and require $x\equiv20\pmod{27}$.
On any $M$ consecutive choices of $a$ in the resulting progression
modulo 27, all except $O(M/\sqrt{\log M})$ admit a merger with
$$
 y=4(2^{h-9}a-1)\equiv20\pmod{27},\qquad 0<y<x,
$$
by source time $h+\lfloor\log_2 M\rfloor$. The implied constant is
**independent of $h$**.

**Proof.** Since $2^h a\equiv21\pmod{27}$ and $2^9\equiv-1$,
$2^{h-9}a-1\equiv5$. The size comparison follows from
$y=(x+1)/128-4$. Halve $y$ twice, then take $h-9$ odd steps.
At times $h-7$ on $y$ and $h$ on $x$ the ordered comparison is
$$
 X=3^{h-9}a-1,\qquad 3^9X+(3^9-1).
$$
These identities require only the indicated number of odd steps,
even if the ascent continues. The input $X$ runs in a progression of
odd step $27\cdot3^{h-9}$. Apply Theorem A. $\square$

For the [long-ascent sample](../../research_report/sections/sufficient_ascent.tex)
$n\in[2^B,2^{B+1})$, $n\equiv-1\pmod{2^h}$, take $h\ge10$,
$B-h\to\infty$. On its intersection with $S$, the relative fraction
missing this smaller-$S$ certificate by time $B$ is
$O(1/\sqrt{B-h})$. Indeed $2^{B-h}<a\le2^{B-h+1}$, leaving
$M=2^{B-h}/27+O(1)$ choices. On the entire sample the same bound holds
with the positive-integer comparison $2^{h-1}a-1$ using gap one.
This addresses a different event from **direct descent** by time $2B$,
handled separately in [Theorem D](DESCENT.md). In that regime, for
$h=\lfloor B/3\rfloor$,
the report proves that direct descent by $B$ is exponentially rare.

## What is missing for Collatz

Equation (1) reduces a start to a strictly smaller positive integer.
The Mersenne comparison does not stay inside $S$. Theorem C does.
Neither shows that any particular comparison target converges.

Almost sure recurrence under independent binary digits does not hold
by assumption for the digits of a specified integer. No null set may
be discarded in a proof of Collatz. In particular even a uniform
exception bound on every interval is compatible with isolated failures.
The [induction obligation](../../research_report/sections/sufficient_global.tex)
remains pointwise. Work on the exceptional pairs must retain the
actual source and prove a reduction, an alternative merger or a
well-founded recursion for each.
