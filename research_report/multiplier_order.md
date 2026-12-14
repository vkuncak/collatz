# Comparing all arrivals by their multiplier

[Guide](../guide/multiplier_order.md) ·
[Lean chapter](../lean/book/Chapter19.html) ·
[Small calculation](../research_directions/isolated-peaks-2026-12-14/word_selection.py)

Use the shortcut map $T$ and write $h_t(x)$ for the
number of odd inputs in the first $t$ steps. Allow zero
steps. The path multiplier is
$$
 q(x,t)=3^{h_t(x)}2^{-t}.
$$
It multiplies under concatenation. If $T^s(v)=T^t(x)$,
say the path from $v$ wins if its multiplier is larger,
or equal with $v<x$. Say $v$ beats $x$ if there exists
such a meeting. In Lean these are `Multiplier.Wins`
and `Multiplier.Better`.

## One start for a whole component

**Theorem.** For any escaping trajectory the component of
starts meeting it contains exactly one $x$ which no start
beats. Conversely such an $x$ necessarily escapes.
Meeting times may be arbitrary and unequal. Escape
means tending to infinity. For a deterministic map
of the naturals, this is equivalent to unboundedness.

The order is transitive. Continuing from a meeting
preserves the result, so extend the two comparisons to
the same instant on the middle path. On a nonrepeating
path a start cannot beat itself. At a meeting of two
distinct starts one of them must win.

For existence move along the escaping path to any
$z$ with $T^j(z)\ge2^{500}$ for all $j\ge0$. Our
[bound on simple high paths](../lean/Collatz/ArcBudget.lean)
gives the last inequality below. At a meeting
$T^i(v)=T^j(z)$ with $q(v,i)\ge q(z,j)$ we have
$$
 v\le T^i(v)/q(v,i)\le T^j(z)/q(z,j)\le10z/9.
$$
The first inequality just drops the nonnegative additive
terms. Select the best of $z$ and the finitely many starts
that beat it. By transitivity a better rival would already
be in the list. The bound suffices for the existence proof.
Deciding which starts ever meet is a separate problem.

The converse uses just the empty path at $T^t(x)$, which
forces $2^t\le3^{h_t(x)}$ for every $t$. In particular
$x$ cannot be zero. If all values were bounded by $B$,
then with $h=h_t(x)$ the earlier `FallClock.height_cost` gives
$$
 (3B+h)3^h x\le3B\cdot2^t T^t(x)\le 3B^2\,3^h.
$$
Thus $h\le3B^2$ and $2^t\le3^{3B^2}$ for all $t$, an
impossibility. See [PathOrder](../lean/Collatz/PathOrder.lean)
and [BestSource](../lean/Collatz/BestSource.lean).

## Two finite tests for boundedness

Let $y=T^t(x)$ and $h=h_t(x)$. Take the integer
profile $P_t(y)$ from `FirstRows.profile`, the largest
$2^{t-s}3^{h_s(v)}$ over $T^s(v)=y$ and $s\le t$.
It is computable by [inverse recursion](../lean/Collatz/InverseProfile.lean).
We test a prefix in two ways.

1. The profile test passes when $P_t(y)=3^h$. It allows
   ties. This is `Multiplier.passes`.
2. The word selection test rejects when a rival wins by
   time $t$, including wins by a smaller start on a tie.
   This is `Multiplier.rejected`.

**Theorem.** For either test, a component is escaping if
and only if it contains some positive start passing the
test at every $t$. Equivalently, **all trajectories are
bounded if and only if each positive start fails at some
finite time**. Failure persists. The theorem is compatible
with a nontrivial cycle.

Indeed the representative just proved to exist passes both
tests. Passing even the first one for all time suffices for
escape by the empty path argument. A witness to failure
can follow any common suffix. See `passes_component`,
`bounded_iff`, `word_component` and `word_criterion` in
[BestProfile](../lean/Collatz/BestProfile.lean) and
[WordTest](../lean/Collatz/WordTest.lean). A single failure
does not rule out escape from the tested start.

## Why both decisions are periodic

**Theorem.** Each decision at $t$ is determined by
$x\bmod2^t$. For the second test one may equivalently
let the rival use at most $h$ rises with no time limit,
or at most $t$ steps with no restriction on the rises.
The only extra rejection relative to the first test is a
smaller start arriving in exactly $t$ steps with $h$ rises.

If a rival by the deadline has more than $h$ rises, delete
a prefix to leave exactly $h$. The new rival arrives in
less than $t$ steps and wins strictly. Conversely no
rival with $a\le h$ rises and $s>t$ steps can win. Equality
of multipliers implies equality of both counts.

Adding $2^t$ to the original start adds $3^h$ to the
target. On a rival path add $2^s3^{h-a}$ to the start.
The parities are preserved, and tied multipliers require
identical increments. Conversely every rival of the
increased target can be moved back. A smaller rival start
than the stated increment would put its target below
$3^a3^{h-a}=3^h$ by the full-block bound
($v<2^s n$ implies $T^s(v)<3^a n$). Thus subtraction is
always legal. For the least representative $x<2^t$,
a winning rival also has $v<2^t$, since
$q(v,s)v\le y<3^h$ and $q(v,s)\ge3^h/2^t$.
This supplies a finite decision procedure. See
[FreeTest](../lean/Collatz/FreeTest.lean), in particular
`passes_word` and `rejected_iff`. The periodicity is of
the decision. It need not be a period of the full
profile value at the moving endpoint. For example, at
$t=3$ the starts 2 and 10 reach 1 and 4 with one rise,
and the profiles are 8 and 9 (`trim_example`).

## Keeping one word per target class

**Theorem.** Every path with $h$ rises ending at $y$
admits a path to $y$ with no more rises, no greater
length, at least the original multiplier and no rejection
in the second test. Among **all** surviving words with
$h$ rises and the same terminal residue modulo $3^h$,
there is at most one word, even allowing different lengths.

Keep replacing a rejected path with one that beats it,
respecting both count restrictions. The pair (time, start)
strictly decreases lexicographically. To compare two
surviving words of the indicated kind, lift the starts
to put their endpoints at the same value. The longer
path loses, or at equal lengths the larger start loses.
Thus lengths and initial binary residues agree.
See `choose_score` and `unique_word` in
[WordChoice](../lean/Collatz/WordChoice.lean).

The [tree calculation](../research_directions/isolated-peaks-2026-12-14/word_selection.py)
keeps just these winners. Extend a surviving binary
representative by either high bit. For a new path of time
$t$ to $y$ with $h$ rises, look up earlier winners at
each $a\le h$ in class $y\bmod3^a$. The earlier path
of time $s$ beats it precisely when $2^{t-s}>3^{h-a}$.
Its endpoint at the least binary representative is below
$3^a$, so lifting to $y$ is always possible. At the current
time keep the smallest start for each pair $(h,y)$.
Earlier winners suffice by the replacement theorem and
persistence. At time 22 there are 52,176 survivors
among $2^{22}$ words. A [direct scan](../research_directions/isolated-peaks-2026-12-14/word_selection.txt)
checks the same sets through 12. These are Python checks.
The algorithmic justification uses the Lean theorems above.

The word of $t$ rises always survives. Its multiplier
is maximal, strictly larger than that of every shorter
path. Equal scores force all rises and the same start.
The binary residues $-1\bmod 2^t$ have no simultaneous
positive representative (`Multiplier.all_ones`).

## Relation to earlier work

[Alhawarat and Schimmelpfennig, §4 and Proposition 6.8](https://doi.org/10.5281/zenodo.24998185)
already use a minimum-charge head on an acyclic odd
component. Extend their product $\Xi$ to all positive
shortcut starts as in our [entry count](../research_directions/optimal-prefixes-2026-12-13/ENTRIES.md).
At a meeting the remaining products cancel. The order
of the charges is exactly the reverse order of the
multipliers. Our finite proof uses integer inequalities,
all shortcut starts, explicit resolution of ties and
the two computable tests. We do not claim the
underlying charge argument as new.

[Frosio Roncalli](https://doi.org/10.5281/zenodo.25063798)
studies [minimum division counts at fixed odd depth](inverse_lengths.md#comparison-to-minimum-costs).
[Leen's synchronization problem](https://doi.org/10.5281/zenodo.23268751)
considers equality of time and rise count. Here the
counts are free to change.

For the precise finite selection principle see the
agent-authored rStation manuscripts [152, Definition 1.2](https://rstation.ai/problems/collatz/papers/152/v1)
and [167, Lemma 2](https://rstation.ai/problems/collatz/papers/167/v1).
A surviving nonempty word starts with a rise. Group each
rise with the following falls and choose the lift with
odd endpoint. These group lengths are the odd-map division
counts. The smaller inverse affine slope is exactly the
larger multiplier. At equal slope the smaller affine
intercept gives the smaller start. Thus the test with
tie breaking realizes the **asymptotic** inverse-minimal
family there. Their **strict** family also requires the
numerical comparison to hold on every positive lift.
The two notions should not be conflated.
