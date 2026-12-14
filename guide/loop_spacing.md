# Why a new degree needs four more falls

[Full proof](../research_report/loop_spacing.md) · [Chapter 16](../lean/book/Chapter16.html) · [Last-step rule](last_step_counts.md)

Look at the heights reached by $(t+1)$-bit starts with
$d$ falls and $h$ rises at step $t=h+d$. Some heights
have both a witness ending in a rise and a witness ending
in a fall. Let $B_d(h)$ count these heights just once
each. This is precisely what we subtract in the last-step
rule for distinct heights.

## The pattern

**Theorem.** For fixed $d\ge2$ the eventual polynomial
for $B_d(h)$ has degree $\lfloor(d-2)/4\rfloor$ in $h$.

| Falls | Growth with many rises | Example |
|---:|---|---|
| 2–5 | Constant | $B_4$ settles at 2 |
| 6–9 | Linear | $B_6$ settles at $2h+19$ |
| 10–13 | Quadratic | $B_{10}$ has leading term $4h^2$ |

The [small formulas](../research_directions/isolated-peaks-2026-12-14/overlap.txt)
come from a separate program. The degree statement holds
for all fall counts. The [Lean proof](../lean-mathlib/CollatzAnalysis/IntersectionDegree.lean)
covers every $d\ge2$, including the two ways of counting
paths, the transfer to distinct heights and the final
comparison of polynomial degrees.

## Two lists running side by side

The test for a shared height reads two [lists of fall counts](fixed_falls.md).
At each step remember the current digits $a,b$ and the
carry $q$. Both digits can stay fixed or decrease. With
new digits $c,e$, the carry must become $(2^c-2^e+2q)/3$.
It must always be an integer. A state can repeat exactly
when $q=2^a-2^b$. Call such a state a loop.

A long path leaves few choices except how long to stay
at its loops. Everywhere else a [rank](../lean/Collatz/PairedCarries.lean)
strictly decreases. Each possible loop gives a place to
put extra time.

* With one loop and a prescribed length, the wait is fixed.
* With two loops there are $N+1$ ways to split $N$ extra steps.
* With three there are $\binom{N+2}2$ ways.

## The spacing rule

The [four-unit lemma](../lean-mathlib/CollatzAnalysis/LoopDistance.lean)
says that from one loop to a different loop the **smaller**
of the two digits must fall by at least four. For example,
these moves spend exactly four.
$$
\begin{aligned}
(5,4,16)&\to(1,4,6)\\
        &\to(0,4,-1)\\
        &\to(0,1,-1).
\end{aligned}
$$
The first and last states can repeat. The third state
cannot, even though it already has the final carry.

To understand the proof, regard a decrease in a digit
as the loss in the corresponding power of two. Discount
all losses by $2/3$ at each step. Reaching another loop
means the two accumulated losses agree. After removing
powers of two and $2/3$, the losses have expansions whose
lengths can be read off exactly. If either list has used
too few levels, agreement forces equal starting digits.
After the first difference, equal digits at a loop
are impossible. [The proof](../research_report/loop_spacing.md#recovering-the-length-of-a-sum-of-drops)
explains where four enters.

## Why counting pairs is enough

The first differing digits put the smaller one at most
at $d-2$. Thus at most $1+\lfloor(d-2)/4\rfloor$ loops
are available. [Translating the example](../lean/Collatz/LoopSpacing.lean)
and swapping the two lists reaches that many. This fixes
the degree for the count of pairs. A height with many
witnesses can contribute several pairs. But at fixed $d$
there are [at most $2^d-1$ witnesses](../lean-mathlib/CollatzAnalysis/WitnessBound.lean)
at any height, independently of $h$. So passing from pairs
to distinct shared heights preserves the growth degree.

The general method of counting words through loops also
appears in [Krieger, Rampersad and Shallit, Theorem 5](https://arxiv.org/abs/0711.4990).
Here every loop takes exactly one step. There are no
congruence conditions on the amount of time spent waiting.
