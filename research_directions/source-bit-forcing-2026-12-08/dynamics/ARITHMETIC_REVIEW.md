# Independent internal review of the source-curvature component

Date: 8 December 2026. Reviewer: the dynamics researcher, independently
of the arithmetic author. This is an internal mathematical and code
review, not external peer review or a Lean replay.

## Reviewed claims

I reviewed the ordinary proof and report fragment in
[SOURCE_CURVATURE_AND_EXACT_LIFTS.md](../arithmetic/SOURCE_CURVATURE_AND_EXACT_LIFTS.md),
then inspected the complete
[arithmetic driver](../arithmetic/verify_source_lifts.py).

The finite-binomial lemma has a unique least-valuation quadratic term.
For `k>=3`, the higher-term valuation gap is at least
`(k-2)s+1-v2(k(k-1))>=1`; the displayed binomial identity and the
bound `v2(k(k-1))<=floor(log2(k))<=k-2` justify this for every positive
even argument, including valuation one.

In the exact curvature proof, `q=A^(2^K)-1` has valuation `s=K+56`
and `b=C^(A^J*q)-1` has valuation `s+3`. The geometric quotient
`x_v` preserves the valuations of `v` and `v-1`. The two summands
after subtracting the linear term have valuations
`2s+3+v2(binomial(v,2))` and `2s+6+v2(binomial(v,2))`.
They differ by three, so cancellation cannot change the first
valuation. The normalization divides by `2^(s+3)`, yielding exactly
the stated `K+56+v2(binomial(v,2))`.

The common-slope factorization correctly compares fixed `K` cylinders
modulo `2^56`. In the adjacent-depth identity, `b^2` and
`(1+b)^2*c` have valuations `2s+6` and `2s+3`; division by
`2^(s+4)` gives `K+55`. Thus the common 55-bit slope and its
precision limitation have separate exact proofs, rather than only
finite numerical support.

Transport to a complete incoming word retains the full affine
numerator and gives `mathcal H=3^a H`, with an odd multiplier. The
short-word inverse keeps the terminal oddness modulus `2^(V+1)`
before dividing by two. Its zero-lift condition is exactly the
existing word congruence, so the proof does not silently turn a common
inverse multiplier into a positive frequency restriction.

The lifting algorithm uses the old `J,K` to form each residual and
slope, and applies the affine theorem only for `V<=K+56`. Its updated
canonical range and the recurrence `K_next=2K+56` are correct. The
report distinguishes an `O(log B)` stage count from bit complexity;
the moving inverse itself remains enormous.

The checker independently compares doubling with one-bit inversion
and checks the complete-word inverse through direct modular odd-step
divisions. That latter check retains enough modulus for every exact
valuation, including terminal oddness. Vocabulary candidates that are
not charged or guarded at their new parameter are correctly described
as an envelope of complete source cylinders, not actual shallow
renewal events.

## Independent arithmetic controls

The review driver [verify_arithmetic_review.py](verify_arithmetic_review.py)
does not import the arithmetic source evaluator. It computes

\[
F(j)=\frac{3^{L_j+2}-3^{165}}{2^{59}}
\]

directly modulo each requested power of two, so the common `+13` is
canceled before the source normalization. It performs 175 exact modular
checks of the common slope, exact curvature at the next bit, adjacent
depth slope valuations, and the 14-bit slope constant. The grid uses
ordinary `J` in `{0,1,11,65539}`, depths `{0,1,13,55,56,110}`, and
arguments `{2,3,4,8,17,32}`. It constructs no full nonbase source.

All checks passed. The [review receipt](arithmetic_review.json) records
the exact SHA-256 bindings of the reviewed files and this review.
The 175 review assertions are separate from the arithmetic component's
primary assertion count and should not be added as independent proof
coverage.

## Outcome and limits

No mathematical or checker defect was found in the reviewed claims.
The only requested consistency change was to identify `512m` as the
frozen parent target and link the current `1500m` conditional refinement.
The source-curvature theorem is independent of either cutoff.

The uniform theorem rests on the supplied ordinary proof. Neither the
new inverse formula nor this review proves a nonzero high inverse bit
on every first-overweight prefix, a prescribed-source weight bound,
or universal Collatz coverage. The incoming source, target and clock
are preserved, and no future guard or central endpoint is inferred
from a parameter-cylinder realization.
