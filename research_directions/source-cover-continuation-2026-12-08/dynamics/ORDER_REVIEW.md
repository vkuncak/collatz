# Independent review of actual order rigidity and return types

Reviewer: `/root/source_arithmetic`, independent internal assistant review.
Date: 8 December 2026.

Reviewed proof: `ORDER_RIGIDITY_AND_RETURNS.md`.
SHA-256: `44e5658f378c8eed6ea039b72a26a7947a870509498b846f77f00b9f8d8d719b`.

## Findings

The finite-segment order lemma is correct with its stated size budget.
Multiplication of the exact odd-step ratios yields the positive logarithmic
correction, strictly less than `D/(3N)`. In the contracting case the total
valuation `w` satisfies `w>D>=1`, so `w>=2`; the imported Rhin estimate
therefore applies with height exactly `w<=T`. Strictness of the correction
retains a strict state comparison when the displayed budget is an equality.
The expanding case is elementary. No first-crossing assumption is used.

The residual specialization retains the original target and the fixed
`n=floor(17L/8)` horizon. In particular `S_h<4L` follows from that specific
horizon and `kappa<8/5`; it must not be extended automatically to every
`n<=3L-2`. The exact integer comparisons at `L=163` and the decreasing
ratio `(1+1/L)^15` correctly prove the size estimate for all larger `L`.

I independently derived the comparison from

    y_i/Gamma_i = 2^L + 13*2^L/3^(L+2)
                   + (1/3) sum_(k=0)^(i-1) Gamma_k^(-1).

Under the retained barriers the normalized correction grows by less than
`(j-i)/3`, giving the same sign conclusion with a compatible polynomial
Rhin budget. This checks the roles of the initial source and target from
an independent affine calculation.

The exact lexicographic order of `(delta_i,theta_i)` follows because the
slacks are integers and the phases lie strictly between zero and one.
Distinct indices have distinct phases. The selected-state local-extremum
corollary preserves the existing full loss-failure hypotheses and does
not identify those indices as extrema of the unselected complete orbit.

The two-type example is also correct. Its full odd-source congruence uses
`S_h+1` bits, with `S_h+1<=2h<=L`. The coefficient difference has a common
dyadic denominator at most `2^S_h`, and `L-S_h>=2h+1`, so the elementary
rank comparison dominates the additive offsets. The valuation word has
no consecutive ones, begins `1,2,1`, and gives the displayed exact turning
count after deleting its first step. The source is explicitly a substitute
source; the proof does not infer prescribed-source membership or full
research-horizon survival.

## Scope

No mathematical correction was requested. These arguments supply
distinctness and actual selected turns on the retained guarded horizon.
They supply neither a finite-prime cover nor an occupation upper bound.
The Rhin estimate is an imported theorem, not established by this review
or by the finite verifier. This review is not external peer review or
Lean verification. Historical source files and receipts were not edited.
