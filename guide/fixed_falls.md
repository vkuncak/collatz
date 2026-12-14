# How often does the same height occur?

[Report and proof](../research_report/fixed_falls.md) · [Chapter 16](../lean/book/Chapter16.html) · [Results](../lean/book/results.html#r-fiber-poly)

After three steps the shortcut map gives
$$
\begin{aligned}
 12&\to6\to3\to5,\\
 13&\to20\to10\to5 .
\end{aligned}
$$
The two starts have the same bit length. Each path uses one
rise and two falls. The paths have the same height at the end
despite disagreeing at every earlier time. How often does
this happen?

## The counting problem

Fix the number $d$ of falls. Vary the number $h$ of rises.
For each $h$ look at step $t=h+d$ from every $(t+1)$-bit
start with those counts. Each choice of the fall positions
gives one start. There are $\binom{h+d}d$ choices. For each
height $y$ reached, count how many starts reach it. Call
this number its **multiplicity**, $m(y)$.

**Theorem.** Starting at $H=(d+1)^2(d+2)$ rises the number
of distinct heights $U_d(h)$ is exactly a polynomial in $h$
of degree at most $d$. So is the number of heights of each
given multiplicity. The same bound works for every
multiplicity and even for the sum of any fixed rational
weight $w(m(y))$ over the heights.

This is an exact reconstruction rule. For any of these
counts $f$ form a row from $f(H)$ through $f(H+d)$. Repeatedly
subtract each entry from the next. With $a_i$ the first
entry of row $i$, starting at row zero, the answer for every
integer $n\ge0$ is
$$
 f(H+n)=\sum_{i=0}^d a_i\binom ni.
$$
The [Lean proof](../lean-mathlib/CollatzAnalysis/FiberPolynomial.lean)
uses finite differences. The cutoff is sufficient. In the
two-fall example the formula already works from zero.

## Turning coincidences into digits

Record the number of preceding falls at each rise. Read
these numbers **backwards**. The word $001$ for 12 has
list $[2]$ and $100$ for 13 has list $[0]$. With two
rises and two falls, the six possible lists give the
following counts.

| List | $[0,0]$ | $[1,0]$ | $[1,1]$ | $[2,0]$ | $[2,1]$ | $[2,2]$ |
|---|---:|---:|---:|---:|---:|---:|
| Multiplicity | 2 | 1 | 1 | 2 | 2 | 2 |

The first and fifth entries form one pair, the fourth
and sixth the other. Thus we get four heights. A list
counts for $1/m$ of its height, so adding those fractions
counts each height once.

To test for equality read two lists side by side with an
integer carry $q$ starting at zero. At digits $a,b$ replace it by
$$
 (2^a-2^b+2q)/3 .
$$
If this fails to be an integer, the heights differ. Otherwise
continue. At the end **any** carry is acceptable. For 12
and 13 we get $(4-1)/3=1$, so they agree.
[Core Lean](../lean/Collatz/FiberCarry.lean) checks the test
and the six-list example.

Why do polynomials appear? Both lists are decreasing in the
weak sense. In one block with the same observed digit,
a rival has limited opportunities to change its own digit
or its carry. A sufficiently long block has to include
a loop, and after leaving that loop the rival cannot
reach another in the block. Stretching the block merely
repeats the loop. The [precise lemma](../lean/Collatz/LongDigit.lean)
says that after $(d+1)(d+2)$ copies, adding another one
preserves multiplicity. The remaining freedom consists of
distributing excess length over at most $d+1$ long blocks.

## Two falls

See the [general last-step bound](last_step_counts.md) and
the [Lean proof of the complete two-fall histogram](../lean-mathlib/CollatzAnalysis/DoubleHeights.lean).

For two falls the first unequal digits must be $2,0$ or
$0,2$. In the first orientation the carry becomes one.
The second list must continue with zeros, forcing the
first to continue with ones. The carry stays one. So
each possible position of the first difference gives
one pair, and each paired list determines that position.
Thus $h$ heights occur twice, the rest once, and
$$
 U_2(h)=\binom{h+2}2-h .
$$
At $t=16$ this explains all 14 repetitions in
[the earlier example](many_peaks.md).

## How large can a group be? [NoLean]

The [independent program](../research_directions/isolated-peaks-2026-12-14/fibers.py)
tracks possible rivals, counting equal states with repetition.
It keeps a generating function for all lengths. For $d=0$
through $8$ the [largest multiplicities](../research_directions/isolated-peaks-2026-12-14/fibers.txt)
over **all** $h$ are respectively
$$
 1,\ 1,\ 2,\ 3,\ 4,\ 5,\ 8,\ 12,\ 18 .
$$
The program checks its answers against direct iteration
on all 117 layers in this range with $t\le16$.

**Open question** How fast does this maximum grow as a
function of the number of falls?
