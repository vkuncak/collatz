# Uniform reductions inside the sufficient-set remainder

Date: 8 December 2026. This checkpoint follows the verified published
[PR #41](https://github.com/vkuncak/collatz/pull/41) head
`cf12e99a0c3d66a4ac6e58bccc695c7a2d9aad0f`.
It continues the main search for smaller mergers inside
S={x>0:x=20 modulo 27}. Universal merger coverage remains open.

## A direct inverse search must have growing depth

The [arithmetic proof](arithmetic/RESIDUAL_INVERSE_FAMILY.md) shows:
if N>=3 and x=20 modulo 3^N, no direct inverse word with at most
N−3 odd inversions can produce a smaller member of S, regardless
of how many even inversions it uses. Therefore no fixed finite list
of direct inverse words can cover S. This is a statement about
direct ancestors. The note supplies actual two-arm mergers showing
why that restriction cannot be dropped.

The proof evaluates the same affine inverse word at 20. The source
congruence would make that value a positive member of S, hence at
least 20. The inverse word has nonpositive additive term, forcing
its slope to be at least one. It therefore cannot reduce any larger
input in the stated class.

## An unbounded inverse family inside the old remainder

For x=20+3^12 t, t>=0, the fixed actual inverse prefix

    OEOOOEEEOEOEOOEEEOE

sends x to 27(17+2^19 t)−1. Here E(z)=2z and O(z)=(2z−1)/3;
letters are applied in the order displayed.

For every r>=9, impose

\[
 17+2^{19}t=3^{r-2}w,\qquad w>0,\qquad
 2^r w\equiv7\pmod9.
\]

The prefix followed by r odd inversions produces

\[
 y=3\cdot2^r w-1\in S,\qquad 0<y<x,
 \qquad T^{19+r}(y)=x.
\]

Each r specifies one complete class of t modulo 3^r. By CRT it
intersects every prescribed expanding-return cylinder, however
large its depth h. The explicit size proof keeps the positive
subtracted offset; r=8 has an exact failure example. The expansion
itself is undone when this rule is expressed from its later endpoint.
The new reduction comes from additional ternary information.

## Every exit pattern has a descending refinement

The [dynamics proof](dynamics/POST_EXIT_RETURN_CYLINDERS.md) treats
all 63 six-bit exit words after h repetitions of 111100. For each
exit word w, an explicit d_w in {4,...,21} fixes the residue of a
later even-run endpoint. Every positive source with x=20 modulo
3^N, N>=3, and actual prefix

\[
 (111100)^h\,w\,0^k,
 \qquad k=18\lceil h/52\rceil+d_w,
\]

has a positive forward return y<x in S. Its complete cylinder is
compatible with x=20 modulo 3^N for every N>=3, including the old
N=12 remainder. The proof bounds the additive offset and compares
with the original x, not merely with the larger expanding endpoint.

This covers exactly one of the 2^k refinements of each exit class.
The relative fraction covered by these particular refinements tends
to zero as h grows. A nonempty family in every exit pattern does
not cover any whole exit class.

There is also a necessary length bound: if a smaller positive y
merges with x after its h expanding returns, in the form
T^u(y)=T^(6h+t)(x), then

\[
 81^h<2^{6h+t+u},\qquad t+u\ge\lfloor h/3\rfloor+1.
\]

Thus both remaining merger arms cannot have fixed bounded lengths
as h grows. An earlier merger is outside this lower bound's scope.

## A common remainder remains explicit

At every h>=1, the conditions

\[
 x\equiv20\pmod{3^{13}},\qquad
 \text{initial word }(111100)^h0000011
\]

give one infinite actual source progression. It escapes the new
inverse family and both even-run constructions, as well as the
older displayed rules. For h>=15, every positive-time iterate
through time 6h+7 stays above the original x. The exact inequality
3^60>2^95 supplies the needed bound after the five exit halvings.
This is a finite-prefix statement, not a counterexample to eventual
descent or to another smaller-source merger.

## Verification and continuation

The primary arithmetic and dynamics suites have **1,266** and
**18,188** exact controls, respectively: **19,454** in total.
Ordinary proofs are separate from finite checks. Independent reviews
and exact input bindings are recorded in [REVIEW.md](REVIEW.md),
[PROVENANCE.md](PROVENANCE.md), and [validation.json](validation.json).

    python research_directions/sufficient-set-residuals-2026-12-08/validate.py

The [next task](NEXT_SOURCE_STEP.md) is to control the unused source
classes without assuming a long even run. No generic endpoint-lattice
optimization is resumed and no global proof is claimed.
