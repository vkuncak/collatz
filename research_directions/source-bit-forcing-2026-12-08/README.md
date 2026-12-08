# Source curvature, first-block credit, and a proved family exclusion

Date: 8 December 2026. Baseline: merged main
`64cfc1f84133411262219cd64539f2e278fc51a1`, following PR #35.
The mathematical parent remains the frozen bounded-entry component at
`ce24e17e00c842717728ec060a246727d5655d84`.

This checkpoint supplies three proved advances toward the source-dependent
upper bound. **The required source count remains open, and no proof of
Collatz is claimed.** The complete source, original target, time convention,
guards, horizon, and endpoint hypotheses retain their previous meanings.

| Contribution | New proved result | What it does not establish |
|---|---|---|
| [First-block variation credit](dynamics/FIRST_BLOCK_VARIATION_CREDIT.md) | Removing the first block before charging later variation saves a term linear in the initial slack. The sufficient weight budget becomes `W_(<=7)<=1500m`, or the stronger count `67 B_(<=7)<=m`. | Neither source condition is proved. The strict-loss contradiction still needs the full feasible critical-total and central-endpoint contract. |
| [Exact source curvature and inverse lifts](arithmetic/SOURCE_CURVATURE_AND_EXACT_LIFTS.md) | A source cylinder is affine modulo an optimal power of two; every cylinder has one common 55-bit slope. Complete charged words have an explicit inverse refinement, and arbitrary inverse precision can be doubled in certified stages. | A zero inverse refinement is still the original terminal-odd word congruence. The formula does not bound the number of successive zeros or make astronomical precision computationally small. |
| [Marked-family source exclusion](strategy/EARLY_RAMP_SOURCE_EXCLUSION.md) | Every member of the exponential marked formal family is incompatible with its prescribed nonbase source. A high inverse bit is forced in its common initial ramp and survives every extension. | The argument uses the family's long initial valuation-three run. It does not exclude arbitrary guarded or first-overweight prefixes with more complicated entry segments. |

## The improved carry comparison

For the unchanged original renewal partition, put

\[
\lambda=\frac{211}{19440},\qquad
\rho_7=\frac{28213}{2177280},\qquad
\mathcal V=U_q-S_p-d,\qquad
A_\ell=\frac23(2^{-\ell}-3^{-\ell}).
\]

The new upper ledger is

\[
\boxed{\Delta e\le\lambda(d-\delta_p)+\rho_7\mathcal V
 +\frac{\mathcal W_{\le7}}{311040}+f_p A_{\delta_p}.}
\]

It holds for guarded positive formal profiles with the original coefficients,
hence also for the guarded actual source. The retained initial slack is at
least 65, and the last remainder is less than `1/(3*2^64)`. That small term
results from combining first-block carry with its variation credit; it is
not a bound on the first-block carry alone.

Under the full retained feasible strict-loss hypotheses,
`W_(<=7)<=1500m` contradicts the necessary carry lower bound for
`m>=147377`. All nonbase prescribed parameters exceed that threshold.
This weakens the previous sufficient budget `512m` for exactly the same
weighted block class. The accompanying count improves from `196B<=m`
to `67B<=m`. The source restriction needed to prove either remains missing.

## What the source arithmetic adds

For the exact prescribed source, define `F(j)=(z_j-z_0)/2^52` and
`H_(J,K)(v)=[F(J+2^K v)-F(J)]/2^K`. Then

\[
v_2\bigl(H_{J,K}(v)-vH_{J,K}(1)\bigr)
 =K+56+v_2\binom v2\qquad(v\ge2),
\]

and every odd cylinder slope is congruent to
`23644743928389883 mod 2^55`, or `8443 mod 2^14`.
The proof uses ordinary finite binomial expansions and preserves the whole
incoming word. It supplies useful exact structure without an independence
assumption on nested source residues.

For the marked formal family, the inherited late-repetition theorem has a
different consequence. Starting at shortcut time 52, the actual run of
valuation three has length less than `10^18(r+1)`. The family's common
ramp would require more than `L/4-35/2` such valuations, impossible for
every nonbase prescribed `r`. Thus the family's formal band and injectivity
properties remain valid, but none of its members is actual. A different
formal family with a complicated initial segment is outside this exclusion.

The [next source task](NEXT_SOURCE_TASK.md) records the remaining upper
bound and the exact distinction between a final-cut budget and the stronger
first-overweight assertion. The complete proof still requires the other
bands, totals, parameter classes, and universal coverage obligations.

## Verification and publication scope

Three primary suites pass **97,946 exact finite controls**: 10,322 arithmetic,
19,776 dynamics, and 67,848 strategy. Independent internal review adds
separately reported controls; repeated canonical runs are not counted again.
The uniform conclusions rest on the ordinary proofs, not finite sampling.
Only the base source is fully materialized. Modular source cylinders and
formal profiles have explicitly different scopes.

Run from the repository root:

    python research_directions/source-bit-forcing-2026-12-08/validate.py

See [provenance](PROVENANCE.md), [review](REVIEW.md), and the
[aggregate receipt](validation.json). The report fragments are supplied for
the next stacked integration checkpoint. The existing 430-page PDF still
records the preceding bounded-entry snapshot until that integration is
built and reviewed. No historical suite, Lean replay, full nonbase source,
external peer review, or universal proof is claimed here.
