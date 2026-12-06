# Rational coverage: finite structure and retained-target continuation

Date: 6 December 2026. Baseline research commit:
c241fb247f409b2be24efa1a19963837755bc33b.

## Established outcome

This component carries out the concrete proof work following the
results-based reorganization of the LaTeX report. It provides four checked
advances:

1. Exact depth levels, hereditary integrality, and quantitative sparsity
   of the rational generator's integer outputs.
2. An independently total maximal-phase certificate tool with the original
   target retained, full maximality guards, and exact finite-phase completeness.
3. A universal, explicitly bounded exit from each fixed cumulative-multiplier
   band of ratio less than six.
4. Complete first-positive-center-tail classifications for the outstanding
   patterned families, including a correction to an older maximality statement.

These are mathematical proofs with exact arithmetic support. They do not
prove universal Collatz coverage, add Lean declarations, establish a new
contiguous verification range, or claim literature priority.

## 1. The rational generator has exact finite levels

For b>0 with 3 not dividing b, the total generator G uses the decreasing
index map H(b)=b/2 for even b and H(b)=(b+3)/2 for odd b>1.

Its first-hit depth is exactly

\[
h(b)=\min\{h\ge0:2^h\ge b,\quad2^h\equiv b\pmod3\}.
\]

For h>=2 the full level is

\[
\{2^h-3P:0\le P<2^{h-2}\}.
\]

The integer outputs have the sharper h(b)=ceil(log_2 b), because a
first-hit integer path of length at least three ends in 8,4,2,1.

If an inverse construction becomes nonintegral, it can never regain
integrality: on a reduced denominator 3^m with m>0, the two inverse
constructors preserve m or increase it by one. Integral odd predecessors
exist exactly for targets congruent to two modulo three.

Let F_r(y) count integral inverse words of length r ending at positive
integer y. It depends only on y modulo 3^r, and its exact residue sum is
4^r. Two independent constructions give the maxima

\[
(M_0,\ldots,M_8)=(1,2,3,5,7,10,14,20,26).
\]

For I(B), the number of distinct integer outputs found among indices at
most B, the complete finite residue certificate implies the stronger bound

\[
I(B)<3B^\delta,\qquad \delta=\frac{\log_2 26}{8}.
\]

Consequently an exhaustive cutoff b<=cX^alpha cannot cover every positive
integer through X for all large integer X if alpha<8/log_2(26), about 1.702.
The note preserves both a simple coarse finite bound and the sharper
one-level bound, using exact integer comparisons.

This is an index-search restriction. It does not exclude later occurrence
of any requested integer or a targeted inversion algorithm.
See [generator/NOTE.md](generator/NOTE.md) and the
[complete residue certificate](generator/residue_certificate.json).

## 2. Arbitrary maximal phases now have a bounded certificate tool

The new synthesizer admits every actual maximal odd/even phase, including
1100, with an initial even-only phase when appropriate. It retains target
N=start and uses the least crossing below that target. The full phase
guard, including the odd endpoint bit, survives clipping and is pulled
back through the accumulated prefix.

For each finite phase budget P, the procedure terminates and succeeds
exactly if the first descent occurs within the first P maximal phases.
For B=bitlength(N), the full inspected word length is bounded by

\[
3(2^P-1)(B-1)+2P.
\]

The independent verifier imports no synthesis or older production
arithmetic. It reconstructs phases with elementary shortcut steps and
recomputes all affine coefficients per bit.

The reset input n_38=(2^230-13)/9 gives a useful exact control:

| Phase budget | Result | Consumed shortcut steps |
|---:|---|---:|
| 4 | Gap immediately before 1100 | 237 |
| 5 | 1100 admitted, still above original target | 241 |
| 122 | Gap | 737 |
| 123 | Exact first descent | 745 |

The initial five shapes (h,e) are (2,1),(227,1),(1,2),(1,2),(2,2).
The corresponding j=550 control also admits 1100.

A successful record gives a guarded descent class above the safe lower
cutoff N. Gaps and least-crossing times remain pointwise at N. No uniform
successful P has been proved.
See [phases/REPORT.md](phases/REPORT.md).

## 3. A finite exit theorem for narrow multiplier bands

For the unrestricted odd accelerated orbit X_0=N, define
A_j=3^j/2^(e_0+...+e_(j-1)). The exact formula is

\[
X_j=A_j\left(N+\frac13\sum_{i<j}A_i^{-1}\right).
\]

Fix rational 0<m<=1<=M and R=M/m<6. If t odd states are distinct and all
their A_j lie in [m,M], integer spacing gives

\[
(6-R)(t-1)\le3(MN-1).
\]

A long enough residence therefore forces a positive cycle. Its affine
multiplier is strictly below one, so continued residence would violate
the lower boundary m. This gives an explicit independently computed exit
bound J=T+q, detailed in [bands/NOTE.md](bands/NOTE.md).

For [1,3], J=39N+2 odd steps suffices. The stopped-orbit statement is
arrival at one or band exit by that bound. The theorem includes
hypothetical nontrivial positive cycles.

Exit may be upward. Neither the direction of successive excursions nor
the offset-sensitive original-target crossing is proved.

## 4. Complete positive-center tails do not settle the residual families

The new classifications retain the input preceding the entire negative
center shadow:

- For every odd L>=3, the word 1^L 0 (10)^q, with
  q=floor((1+v2(L-1))/2), stays above 2^L-1 at every nonempty prefix.
- For 2^(3t)-5 with odd t, the complete first exit-and-tail block closes
  exactly for t=1,3,5,7,9,11,13. No prefix closes for any odd t>=15.
  The t=1 case stops at one before any alternating tail is appended.
- For 2^(11t)-17 with t=1 modulo 4, the complete block closes exactly for
  t=1,5,9,13. Every prefix remains above the original input for the
  remaining parameters in that residue class.
- For every reset n_j=(2^(6j+2)-13)/9, the first maximal tail has
  q_j=1+floor(v2(3j-1)/2) pairs and still cannot discharge the original target.

In particular the older statement of a one-pair maximal reset tail for
all j was too broad. It holds for even j, including both previously used
residual congruence classes. At j=3 the maximal tail has two pairs.
The LaTeX report is corrected; prior frozen source receipts are preserved.

For a prefix with k_0 steps and s_0 odd steps, slope contraction after
q alternating pairs requires 5q>19s_0-12k_0, since 3^12>2^19. The available
first-tail lengths are too short in the indicated infinite failure
ranges. No unjustified logarithmic estimate is used for the unrestricted
defect-seventeen valuation.
See [centers/NOTE.md](centers/NOTE.md).

## 5. Verification and precise remaining task

The component receipts record 9,841 independently reconstructed residue
entries through depth 8, 10,923 generator-index checks, 57 phase-budget
boundary certificates, 22 adversarial rejections, 1,206 band controls,
and 643 center/tail checks. Counts describe different, overlapping finite
checks and should not be added as distinct trajectories.

The root [independent checker](verify_independent.py) imports no component
implementation. It rebuilds all 6,561 entries of the eight-step table,
reconstructs 2,731 generator indices, literally replays all 9 stored phase
certificates (268 maximal phases; 8,854 full-phase shortcut steps), checks
9 successful class lifts, and replays 25 whole-tail boundary cases.

Two independent reviews checked the band proof. Separate cross-reviews
checked the generator and center arguments and the LaTeX statements.
These reviews and exact checks are not new Lean formalizations.

The finite-tool obligation is now met. The next universal proof would
need a parameterized, well-founded closure across successive actual
center exits, or a theorem that directly covers every positive integer
in G's image. Neither a single locally contracting tail, a small
exhaustive generator cutoff, nor arbitrary repetition of the old grammar
supplies that result.

## Reproduce

From the repository root:

    python3 collatz_ordinal/coverage_continuation/generator/check_generator.py
    python3 collatz_ordinal/coverage_continuation/phases/check_phases.py
    python3 collatz_ordinal/coverage_continuation/bands/check_bands.py
    python3 collatz_ordinal/coverage_continuation/centers/check_tails.py
    python3 collatz_ordinal/coverage_continuation/verify_independent.py

All work here is isolated from the previous frozen components.
