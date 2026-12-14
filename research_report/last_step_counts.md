# Pascal's rule with a correction for shared heights

[Guide](../guide/last_step_counts.md) · [Counting polynomials](fixed_falls.md) ·
[Chapter 16](../lean/book/Chapter16.html) · [Lean verification](../lean-mathlib/README.md#the-last-step)

## The bound and its equality cases

Keep the convention of the [fixed fall count](fixed_falls.md).
For $h$ rises and $d$ falls, let $U_d(h)$ count the distinct
heights $T^{h+d}(x)$ from all $(h+d+1)$-bit starts $x$ with
these counts.

**Theorem.** For all $d\ge1$ and $h\ge0$,
$$
 U_d(h)\le 1+\binom{h+d-1}d.
$$
Equality holds **if and only if**
$$
 d\le3,\quad\text{or}\quad h\le1,\quad\text{or}\quad(d,h)=(4,2).
$$
In particular, of the $\binom{h+d}d$ entries, at least
$\binom{h+d-1}{d-1}-1$ are lost on counting each height
once. This includes the loss $h$ with two falls and
$h(h+3)/2$ with three. With zero falls there is just
one word and one height.

The [proof in Lean](../lean-mathlib/CollatzAnalysis/LastStepBound.lean)
includes the exact equality criterion (`ceiling_iff`) and
three small finite cases verified by `decide +kernel`.
The bound applies immediately, including before the
polynomial cutoff. The [equal-height test](../lean/Collatz/FiberCarry.lean)
and [interpretation of the counted sets](../lean-mathlib/CollatzAnalysis/BandFibers.lean)
are the same as for the polynomials.

## The shared heights

For positive $d,h$, split the words according to their **last**
letter. A height may be attained by a word ending in a fall,
a word ending in a rise, or both. Write $B_d(h)$ for the number
of heights attained in both ways. Count each such height once,
regardless of its number of witnesses.

**Theorem.** The exact recurrence is
$$
 U_d(h)+B_d(h)=U_{d-1}(h)+U_d(h-1).
$$

**Proof.** In the reversed list of counts of earlier falls,
a word ending in a rise starts with digit $d$. Removing
this digit leaves any legal list of length $h-1$ with
ceiling $d$. Comparing any two such lists for equality of
the output, the two initial $d$ digits give a carry of
zero, so they can be erased. A word ending in a fall
uses only digits up to $d-1$. Its last fall is erased
by lowering the ceiling. The test for equality uses only
the digits. Hence each part has exactly as many different
heights as the corresponding shorter layer. The height
values themselves may change, as may the starts. Applying
inclusion and exclusion proves the relation.

[LastStepSets](../lean-mathlib/CollatzAnalysis/LastStepSets.lean)
uses `same_images` for the two changes of output map and
`count_last` for the recurrence. Its convention is that
`overlap d h` uses **one more** fall and **one more** rise,
so that both predecessor layers exist.

## A forced overlap

With one fall the first distinct digits must be 0 and 1.
The carry cannot start, so $U_1(h)=h+1$.

For $d=b+2$ and $h\ge1$ take the two reversed lists
$$
 ((b+2)(b+1)^{h-1},\ b^h).
$$
Superscripts on digits denote repetition. The first digits
give carry $2^b$, and the rest preserve it. One word ends
in a rise and the other in a fall. Thus $B_d(h)\ge1$.
[MeetingDigits](../lean/Collatz/MeetingDigits.lean)
proves this comparison (`bridge`).

For two falls, any shared height uses digit 2 opposite
digit 0. In fact the entire list on the fall side must
be zero. This proves $B_2(h)=1$. For three falls, digit
3 must be opposed by digit 1. The new carry is 2.
The next digits must be $2,1$ or $0,1$. The first choice
returns to carry 2. The second choice leaves carry 1
with the first digit now forced to stay zero. The next
step would require $3-2^b$ divisible by three, which
is impossible. So $0,1$ can occur only at the end.
The entire list on the fall side must consist of ones,
giving $B_3(h)=1$. For $h\ge2$ there are already three
witnesses to this one shared height. The number of
witnesses and the correction count different things.

## Why the strict cases propagate

Let $D_d(h)=1+\binom{h+d-1}d-U_d(h)$ for $d\ge1$,
temporarily allowing signed values. The boundary values
$D_1(h)$ and $D_d(0)$ are zero. By Pascal's identity,
for $d\ge2$ and $h\ge1$,
$$
 D_d(h)=D_{d-1}(h)+D_d(h-1)+B_d(h)-1.
$$
All terms on the right are nonnegative by induction.
Thus $D_d(h)\ge0$ and a positive value propagates in both
directions of increasing parameters. The forced overlap
proves equality through $d=3$. At one rise the two
possible nonzero residues modulo 3 both occur for $d\ge1$.

The three remaining finite checks count the residues of
the affine constants modulo $3^h$.

| Falls | Rises | Heights | Bound |
|---:|---:|---:|---:|
| 4 | 2 | 6 | 6 |
| 4 | 3 | 15 | 16 |
| 5 | 2 | 6 | 7 |

Every other strict case is obtained from one of the last
two by increasing either coordinate. This proves the
criterion for every $d,h$. The Lean proof `ceiling_back`
runs the implication backwards from equality to equality
in both smaller layers.

## All multiplicities with two falls

For $d=2$, there are precisely $h$ heights of multiplicity
two, $\binom{h+2}2-2h$ of multiplicity one and none of
higher multiplicity. For the maximum, take three lists
giving the same height. Cancel their common initial twos.
If at least two now use only zeros and ones, those two
are equal. Otherwise two begin with 2 and face a third
beginning with 0. Both tails after the 2 are forced to
be all ones, so these two lists are equal. Thus no three
distinct lists work. The loss from counting distinct
heights is consequently the number of doubles. The
formula for $U_2(h)$ proves the count. See `triple_two`
in [MeetingDigits](../lean/Collatz/MeetingDigits.lean) and
`two_mult`, `double_count` and `single_count` in
[DoubleHeights](../lean-mathlib/CollatzAnalysis/DoubleHeights.lean).

## Relation to the earlier results

The [parity bijection and affine expansion](fixed_falls.md#comparison-with-earlier-work)
supply the words and the residue test. Pascal's identity
counts all words. Retaining the intersection of the two
height sets gives the correction for distinct heights.
The fixed-count entropy comparison in [the earlier note](../research_directions/inverse-competition-2026-12-13/ENTROPY.md)
does not determine this correction. We have no priority
claim for this refinement.

**Open question** What is the degree of the eventual
polynomial for $B_d(h)$? The recurrence and the
[counting theorem](fixed_falls.md) give a polynomial.
A bound on its growth would tell us how much of the loss
at large $h$ comes from collisions already visible with
fewer falls.
