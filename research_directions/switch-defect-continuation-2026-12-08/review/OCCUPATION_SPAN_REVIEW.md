# Independent review of occupation profiles and span variation

Date: 8 December 2026. Reviewed source:
`../occupation/OCCUPATION_SPAN_VARIATION.md`.
Reviewed final-source SHA-256:
`611ef5b599a44803f3626a38abd865f6bf0c6e7862b1b46b8701cf7e253e8fc6`.

This is internal assistant review by a separate worker. It is not
external peer review, a historical suite replay, or Lean verification.

## Result

**Accepted as an ordinary proof of the displayed necessary conditions and
their conditional exclusion transfer.** No source-dependent occupation or
sign-change upper bound is established. The distinction is explicit in
the note, and the new inequalities do not prove coefficient crossing.

## Independent mathematical checks

The weighted shallow mass is correctly defined with factors `15,7,3,1`
at exact slacks zero through three. At every deeper coordinate the
residual weight is at most one sixteenth of its full weight. This proves
`R_d<=(H_d+J)/16`. Rearranging the existing loss-failure inequality gives
the exact coefficients `13/3` and `32/3`, so the exposed and unexposed
intervals can be estimated separately without losing their overlap.
The resulting rotation remainder cost is exactly nine. Substituting
`d>=3(m-1)/4` and `h<=(m-1)/4` gives the stated slope and constant.

The nested-count identity
`15n_0+7n_1+3n_2+n_3=8E_0+4E_1+2E_2+E_3` is exact. The strict constant
bound `C<59/3` preserves a strict conclusion even though the weighted
mass is bounded by counts using a weak inequality. Dividing by fifteen
and rounding a strict lower bound requires `floor(value)+1`; this is
the formula used in `e_*(m)`. The new four-bit cutoff is correct:
the affine lower bound is positive at 835 and negative at 834.

For the actual occupation transfer, slack at most `v` implies coefficient
below `2^(v+1)`. The previous affine-offset estimate, the retained horizon,
and `2^L>16L+30` give the stated intervals `[N,3N)`, `[N,5N)`, `[N,9N)`,
and `[N,17N)`. Only `E_v<=V_v` is used. Visits are counted with
multiplicity and no converse or distinct-state premise is introduced.

The affine Diophantine inequality is valid for every positive integer
length and every integer division count. In the expanding case,
`65D-41w` is a positive integer, giving the lower bound directly.
In the contracting case, the lower rational logarithm bound restricts
the least possible integer `w`; the upper logarithm bound then reduces
all lengths through 61 to the finite exact inequalities in the note.
Their minimum was independently recomputed as `52/6273` at `D=41`.
From length 62 onward the claimed right side is negative, so no further
finite scan is needed. The determinant equals one at `(12,19)` and
`(53,84)`, and their expanding signs give exact equality. Convex
interpolation of these two equality constraints proves the stated
optimality among single affine bounds in the declared mean-length range.

Summing the inequality over every return correctly charges the total
span, including long returns. At the shallow checkpoints, logarithmic
coefficients lie strictly in `(0,4)`. A constant-sign run therefore has
total variation strictly below four, even if it contains many returns.
For a nonempty sequence with `V` sign changes, the strict inequality
`4(V+1)>total variation` yields exactly the displayed floor bound.
The strict upper rational approximation to the span coefficient preserves
the integer endpoint case. The special cases with zero or one shallow
checkpoint are checked separately and give zero as required.

The rational slopes and constants in both sign-change bounds were
independently recomputed, as were all three integer-power comparisons
supporting the logarithm sandwich. No decimal approximation is needed
for these checks or the proof.

## Scope clarification and finite evidence

On a merely feasible prefix, the terminal coefficient is defined using
the declared critical total, not an assumed actual future division sum.
The author applied this requested notation clarification. For a full
actual survivor the two interpretations coincide.

The verifier and its receipt were inspected. They report 34,322 exact
assertions, including the complete 61-case contracting certificate,
rounding controls, synthetic formal profiles, and exact bounded
coefficient paths. The synthetic paths and profiles are clearly labelled
as lacking a prescribed-source realization claim. This review did not
rerun the entire author driver; any root integration replay belongs in
the root validation record. The independent arithmetic checks described
above were performed directly.

The proposed downstream transfer is logically correct: a source-dependent
upper bound contradicting one of these necessary conditions would exclude
the unchanged central-band contract. The current note supplies the
necessary conditions, not that missing upper bound. Other endpoint bands,
deficient totals, and the safe-budget crossing objective remain open.
