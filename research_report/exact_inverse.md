# A finite run of exact inverse estimates detects convergence

[Guide and examples](../guide/exact_inverse.md) · [Chapter 36](../lean/book/Chapter36.html) ·
[Research log](../research_directions/inverse-error-2026-12-15/README.md)

Fix $x>0$. At date $n$ put $y=T^n(x)$ and consider all
$T^s(a)=y$ with $s\le n$. Let $A_n$ be the least such $a$.
Write $q=3^h/2^s$ for the multiplier of a visit with $h$
odd inputs. Let $D_n=\lfloor y/\max q\rfloor$ and $E_n=D_n-A_n$.
We have $A_n\le D_n$ since $qa\le y$. All quantities are
computable by finite inverse search. At a fixed target we
also write $A(n,y),D(n,y),E(n,y)$.

**Main result (Lean).** In any $L$ consecutive dates with
no visit to one, the count $Z$ with $E_n=0$ satisfies
$10Z\le L+45x$. Consequently the following are equivalent.

* $x$ reaches one.
* $E_n=0$ for every sufficiently large $n$.
* There are arbitrarily long consecutive runs with $E_n=0$.
* There is one run with $E_n=0$ of length $5x+1$.

The last run necessarily contains a visit to one. Its
starting date is unbounded by this argument. No convergence
hypothesis enters the equivalence. [CycleSpacing](../lean-mathlib/CollatzAnalysis/CycleSpacing.lean)
discharges the only number-theoretic premise in the core proofs.

## Two parity patterns

For one visit define its remaining rounding room $u=q(a+1)-y$.
The floor of $y/q$ equals $a$ exactly when $u>0$. A rise
sends $u$ to $(3u-1)/2$ and a fall to $u/2$.
The initial value one is fixed by rises. The first fall
leaves $1/2$, after which either step gives $1/4$. Any
subsequent rise makes the room nonpositive permanently.
Thus $u>0$ exactly on the words
$$
               1^i0^j \quad\text{and}\quad 1^i010^j
               \qquad(i,j\ge0).
$$

**Theorem (core Lean).** $E(n,y)=0$ iff **some** visit
from $A(n,y)$ by $n$ has one of these two forms. Indeed
every maximizing source lies between $A$ and $D$. If $D=A$,
a maximizing visit gives the required word. Conversely a
visit of this form from $A$ gives $D\le A$ by maximization.
See `exact_shape` and `zero_iff_shape` in
[RoundingRoom](../lean/Collatz/RoundingRoom.lean).
[MovingRow](../lean/Collatz/MovingRow.lean) includes two
short worked examples checked by kernel reduction.

## The largest height with zero error

**Theorem (core Lean).** If $A(n,y)<2^k$ and $E(n,y)=0$,
then $y<3^k$. Equality with $3^k-1$ is attained at date
$k$ from $2^k-1$. For $y>0$ there is an exact visit from
$A(n,y)$ of length at most $\min(n,2k+2)$.

Put $a=A(n,y)$. Initial rises require $2^i\mid a+1$,
hence $i\le k$ and $h\le k+1$. Use
$2^s y<3^h(a+1)$. If $h\le k$, then
$y<(3/2)^h2^k\le3^k$. If $h=k+1$, at least one
fall is necessary, giving $y<(3/4)3^k$. For sharpness
the shifted growth inequality
$2^s(y+1)\le3^s(a+1)$ forces $a\ge2^k-1$ for any
visit to $3^k-1$ by $k$. The all-rise word is exact.
For the duration bound use the empty visit to get
$a\le y$. Positivity gives $2^sa<3^h(a+1)\le2^{2h+1}a$
and hence $s\le2h$. See [ExactHeights](../lean/Collatz/ExactHeights.lean).

For the maximum over starts below $2^k$ **through**
a given time, every new record after $k$ must therefore
have positive error. This does not imply a miss at the
cutoff $2^k$ or a change of maximizing row. For example
at date five the target 71 has $A=27$, $D=28$ and the
same winning source 27. See [the separation of the
two errors](clock_agreement.md).

## A least source that stays fixed

**Theorem (core Lean).** The sequence $A_n$ is nonincreasing.
Extend a witnessing visit by the same suffix as $x$.
Its length stays within the new deadline. Thus $A_n$
eventually equals some $a$ with $1\le a\le x$ and
$a\le T^n(x)$ for every $n$. This last inequality uses the
empty visit and the minimum of the whole sequence $A_n$.
If $x$ escapes, the height bound already implies eventual
strict error. If $x$ reaches one, both $1$ and $2$ are
reachable from one in at most one step, giving eventual
zero error. See [ExactTail](../lean/Collatz/ExactTail.lean).

## Why cycles cannot give long runs

**Theorem (Mathlib).** A positive shortcut loop of length
$P>0$ avoiding one with all heights at least $2^k$ satisfies
$P>10(2k+5)$. The period need not be primitive.

Rotate to its minimum $w$. We have $w\ge2^K$ for
$K=\max(k,20)$ by the [kernel prefix](../lean/Collatz/Prefix.lean).
Put $h$ equal to the odd count of the loop. The relative
gap with $G=2^{10+\lfloor P/1300\rfloor}-1$ gives
$3^h<G(2^P-3^h)$ by [Cofactor.distance](../lean-mathlib/CollatzAnalysis/Cofactor.lean).
The [suffix estimate](../lean-mathlib/CollatzAnalysis/CyclePair.lean)
`price`, with $D=PG$ in that lemma, implies
$$
    2(w+1)P < (P-h)P(G+1),\qquad
    2(w+1)<P2^{10+\lfloor P/1300\rfloor}.
$$
But $P\le20k+50$ would give $P\le23K\le2^{\lfloor K/2\rfloor}$
and $\lfloor K/2\rfloor+10+\lfloor P/1300\rfloor\le K$.
For the exponential comparison induct on $j\ge10$ to get
$23(2j+1)\le2^j$. This contradicts $w\ge2^K$. This use of
the cycle bound needs neither an external verification
threshold nor a hypothesis on logarithmic forms.

## Counting on a fixed row

Put $b(a)=2\lfloor\log_2 a\rfloor+5$. Take any block
of at most $10b(a)$ dates avoiding one on which
$A_n=a$. Its heights are distinct. A repeat would
give a loop in that block with all values at least $a$,
contrary to the period estimate. Every correct height
occurs within the first $b(a)$ positions on row $a$ by
the duration bound with $k=\lfloor\log_2 a\rfloor+1$.
Hence $Z\le b(a)$. See [ExactBlocks](../lean/Collatz/ExactBlocks.lean).
In particular, if one is never reached, every sufficiently
late block of length $10b(a)$ for the eventual least row
has at most a tenth of its dates correct. A block with
constant row and $b(a)+1$ consecutive correct dates forces
a visit to one within the block.

## Paying for a change of row

Let $r(a)$ count trailing binary ones and $s(a)$ the sum of
the binary digits. The two shapes give $h\le r(a)+1$,
so we can replace $b(a)$ in the count by $c(a)=2r(a)+3$.
Adding one gives $s(a+1)+r(a)=s(a)+1$. Consequently
$$
 W(x)=\sum_{a=1}^x c(a)=5x+2-2s(x+1)\le5x .
$$
See [RowBudget](../lean/Collatz/RowBudget.lean).

**Theorem (Lean).** For $L$ dates starting at $n$ with
no visit to one,
$$
                  10Z\le L+9W(A_n)\le L+45x.
$$
Cut at the next strict drop in least source, the end
of the block or after $10c(A_n)$ dates, whichever comes
first. Write $d$ for the piece length and $z$ for the
correct count there. If full, $10z\le d$. Otherwise
$z\le\min(d,c(A_n))$ gives $10z-d\le9c(A_n)$.
The row drops or the block ends. The drop in $W$ at a
row change pays at least $c(A_n)$, so induction on the
remaining length gives the inequality. See
`LongLaps.moving_bound` in [MovingRow](../lean/Collatz/MovingRow.lean).

## A single run of prescribed length

Substitute $Z=L=5x+1$ to get a contradiction. The
implications in the other direction follow from eventual
exactness. The pointwise equivalences and the versions
for `CollatzConjecture` (the ordinary clock) are in
[CycleSpacing](../lean-mathlib/CollatzAnalysis/CycleSpacing.lean).

The [deadline criterion in 207](https://rstation.ai/problems/collatz/papers/207/v1)
uses smaller competitors on lifts. The criterion here uses
the integer error on one unlifted trajectory. It includes
the cycle case. The two parity patterns use the usual
affine recursion. We use the [existing power comparison
and its attribution](../lean/book/related-work.html#lit-formalization)
for the period estimate. The contribution here is the
combination of these ingredients into a count for **any**
interval of one trajectory. We make no priority claim for
the underlying parity and power estimates.

**Open question** How does the size of the error vary with
time on a single fixed trajectory? The [growing worst
case](bounded_winners.md) allows a new start and target
for every deadline.

## Verification

The [core receipt](../lean/fall_clock_verification.txt)
and [Mathlib receipt](../lean-mathlib/clock_verification.txt)
include the axiom queries. The new theorems need no
native evaluation. To replay the proofs, run

```sh
cd lean
lake build Collatz.MovingRow
lake env leanchecker -v Collatz.RoundingRoom Collatz.ExactHeights Collatz.ExactTail Collatz.ExactBlocks Collatz.RowBudget Collatz.MovingRow
cd ../lean-mathlib
lake build CollatzAnalysis.CycleSpacing
lake env leanchecker -v CollatzAnalysis.CycleSpacing
```
