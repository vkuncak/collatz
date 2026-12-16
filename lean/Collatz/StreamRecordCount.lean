import Collatz.StreamEdgeProfile

/-!
# All earlier dates in one pass

Write $A_{d,j}$ for the number of surviving cells in
the table at date $d$ with $j$ extra rises. In particular
$L_s=A_{s,0}$ counts the ordinary winners in the first
binary period. At a refinement there are $3A_{d,j-1}$
available cells, of which $A_{d,j}$ remain. Read each
ordinary winner at time $s>0$ once, recording the slot
of its incoming edge. The [resulting identity](results.html#r-edge-count),
proved with Mathlib, is
$$
 L_s=\sum_{k:\ i_k\le s}
       (3A_{s-i_k,j_k-1}-A_{s-i_k,j_k}),
       \qquad (i_k,j_k)=\operatorname{slot}(k).
$$
All terms are nonnegative. We can now count removals
for all $d$ and $c$ with $d+c\le s$ using the ordinary
winning paths through $s$. At any particular edge we
can also produce the affine formula from Chapter 88.

## Exercise 90.1

**Statement.** Why are there just two summands at $s=5$?
How could we check their sum?

<details class="proof" markdown="1">
<summary>Solution</summary>

Only $(1,1)$ and $(3,2)$ fit. Count new removals at
date four with the first extra rise, and at date two
with the second. There are three removals of the first kind,
from starts $11,23,47$ at date four. There is one
of the second kind, from $31$ at date two. The
ordinary winners at five are $7,15,31,27$, respectively.
For example $T^2(31)=71=T^5(27)$. The rise counts
are two and four. Thus the identity gives $4=3+1$.

</details>

**Open question.** Which of the arithmetically eligible
gaps occur on actual edges, at some date or already at
the root? The Lean statement is (`Credit.AllSlotsOccur`).
-/

namespace Collatz.Credit

theorem first_slots : (List.range 8).map slot =
    [(1,1),(3,2),(6,4),(9,6),(11,7),(14,9),(17,11),(19,12)] := by decide +kernel

/-!
# What to put in a language of programs

A counter for rises and the date tell us whether the
leading coefficient has dropped below one. These two
numbers can share a small circuit. They do not tell us
which heights two paths reach. The address in the
ternary tree carries that extra information for winners.

For **inverse reachability** without a winning condition,
use `Credit.inspect`. It can ask about any source or a
whole set of sources by a deadline. For the bounded
**smaller visitor** question we can first reject an
ordinary loss, then apply `Credit.query`. On the high
copies this decides existence. A successful instruction
(`Credit.Ticket`) even returns an affine formula.
The earlier branches discarded by the winner test can
matter again if we ask for **all** visitors.

## What bounded counters would cost [NoLean]

There is a limitation on replacing binary registers by
a fixed number of ordinary counters. Suppose a machine
has $q$ control states and $b$ initially zero nonnegative
counters. Let each input digit change each counter by at
most $C$, with no other moves. At a cut on $n$-digit
inputs it has at most $q(Cn+1)^b$ configurations.
[Chapter 79](Chapter79.html) requires at least
$2^{\lfloor n/36\rfloor}$ even with nondeterminism,
for exact or cumulative arrival at one by the specified
date. This applies to exact meetings at date $n$ as
well. Fix the other start to 1 for even $n$ and 2 for
odd $n$, so its height at the test is one.

Allowing multiplication in one move changes the model.
The affine carry in [Chapter 64](Chapter64.html)
can store a value exponential in the date, with only
linearly many **bits**. This helps evaluate a program.
Ruling out all exceptions still requires a proof about
the values the registers can take.
-/

/-!
# Questions connecting the chapters

**Open question.** For starts in $[2^n,2^{n+1})$, observe at
$d=n+m$. Let a smaller visitor take up to $d+c$ steps.
If $m+c=o(n)$, does the number of starts with no such visitor
have exponent $H_2(\log_3 2)$? The Lean statement is
(`CollatzAnalysis.SurvivorQuestions.NearWidthExponent`).

Can we combine the prefix test in
[Chapter 86](Chapter86.html), the bound for a late
first loss in [Chapter 19](Chapter19.html) and the
mass in [Chapter 89](Chapter89.html)? The aim is to
count smaller-visitor survivors when both the observation
date and the rival deadline exceed the input width.
A first meeting can now have a **longer** rival.
This changes which path needs to be shortened to align
the final steps.

**Open question.** Are there fixed integers $a>1$ and $b\ge0$
such that observing at $an$ and allowing the rival another $bn$
steps leaves only subexponentially many survivors in
$[2^n,2^{n+1})$? The Lean statement is
(`CollatzAnalysis.SurvivorQuestions.SubexponentialAtLinearBudget`).

**Open question.** Can the interval method of
[Chapter 87](Chapter87.html) and the four lists in
[Chapter 51](Chapter51.html) enumerate just the
surviving starts with less memory? Charge work to
the number of paths, the diagram size and the output
separately. At a fixed bit width, verify the address
restriction before using the parity count.

**Open question.** Do close ties on actual edges occur
often enough to control the time of a new maximum?
Combine this chapter's parent multiplier with
[first appearances](Chapter21.html), [the comparison
of two peaks](Chapter74.html) and [time and rank](Chapter77.html).
A larger height from a different start is useful for
a band maximum, but does not certify a later peak on
one specified trajectory.

The results leave both escape and nontrivial positive
cycles open. They do not certify convergence through
$2^{64}$.
-/

end Collatz.Credit

namespace Collatz.Credit

/-- Every arithmetically allowed pair of extra time and extra rises occurs
between two consecutive ordinary winners, somewhere in the inverse tree. -/
def AllSlotsOccur : Prop := ∀ k : Nat, ∃ d x v : Nat,
  Edge d x (d + (slot k).1) v ∧
    oddCount (d + (slot k).1) v = oddCount d x + (slot k).2

end Collatz.Credit
