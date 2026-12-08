# Changing-slack renewals, source words and proof completion

Date: 8 December 2026. Published baseline: merged PR #34,
`e731a87a42f0c29361c10958a13299b836807c8e`.

This is a fresh reconstruction of the unpublished continuation after a
workspace reset. The [recovery record](RECOVERY.md) identifies the lost
local snapshot and distinguishes prior observations from current checks.
The reconstructed component passes **147,643 exact finite assertions**:
51,811 renewal, 91,440 arithmetic and 4,392 strategy controls. Independent
internal reviews bind the reconstructed proof, checker and transcription
files. The lost receipt's counts are not reused.

## What is proved

| Direction | Result | Remaining boundary |
|---|---|---|
| Changing-slack residence | A guarded actual interval with mechanical valuations and slack in `{sigma,sigma+1}` has at most `2*ceil(12*(L+sigma+1)/19)+1` visits. | An arbitrary two-level slack word need not be mechanical. |
| Full formal-tail exclusion | A positive switching-tail completion satisfies the critical total and strict real central band, has linear expensive renewal cost, and exceeds the actual mechanical residence bound for `L>=900`. | Its formal theorem does not assert integer checkpoints; the actual exclusion does not cover arbitrary switching words. |
| Deep-entry variation | For original expensive blocks entered at slack at least `D+1`, `(D-5)*J_D<=U_q-S_p-d` for `D>=6`. | The remaining shallow entries are not counted. |
| Exact prehistory | The actual odd word from the original Mersenne target to `z` is `Q=(1^(L-1),2,3,3)`. | Earlier states are used for windows; the current clock and normalization are unchanged. |
| Global past dictionary | Selected expensive terminal words of length `k6=ceil(12*(L+6)/19)` are globally distinct, including early endpoints. Charged levels zero through five use `k5=ceil(12*(L+5)/19)`. | Injectivity gives an exact count, not a small upper count. |
| Two-sided capacity | Past and future words specify one CRT class modulo `3^k*2^(v+1)`, with interval capacity `ceil(V/M)`. | A sufficiently small prescribed-source cover is unproved. Generic centers are not prescribed-source realizations. |
| Full-proof contract | Sound smaller-input certificates covering a residual frontier and its complement prove convergence by strong induction. | Both exhaustive coverage obligations remain unproved. |
| Carry/crossing separation | The formal all-one continuation after `P` has tiny original carry, no expensive renewals, and no coefficient crossing. | It fails the critical total and actual oddness; it is a control of the real relaxation. |

The report also integrates the unchanged published
[terminal-depth ledger](../renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md).
Its direct sufficient count `29*B_*<=m` would contradict retained
nonbase strict-loss failure. The arithmetic dictionary lets this count
be restricted to charged terminals at levels zero through five. Neither
source count has been proved.

## Exact scope

Retain `r=4+2^54*j`, `L=2*3^r+1`, original target `N=2^L-1`,
source `z=(3^(L+2)+13)/128`, the sixteen-valuation prefix with
`p=16,S_p=51`, and the shortcut clock from `2z`. Use the original
`Gamma_i`, incoming carry, horizon `n=floor(17L/8)` and cut
`q=p+floor(3*(n-p)/4)`. A guard through `q` does not assert one at
`q+1`, an actual future critical total, or central-band membership.
Full endpoint hypotheses remain required for the loss-failure lower bound.

The current target remains a prescribed-source upper bound on expensive
changing-slack renewals. Other bands and totals, residual parameters,
coefficient crossing or a replacement descent mechanism, and universal
complementary certificate coverage remain separate proof obligations.
The goal is a complete Collatz proof; this component does not establish it.

## Read and reproduce

- [Renewal proof](renewal/CHANGING_SLACK_MECHANICAL_TAILS.md).
- [Source arithmetic proof](arithmetic/SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md).
- [Proof-completion contract](strategy/PROOF_COMPLETION_CONTRACT.md).
- [Internal review](REVIEW.md) and [provenance](PROVENANCE.md).
- [Fresh aggregate receipt](validation.json).

Run `python research_directions/changing-slack-renewals-2026-12-08/validate.py`
from the repository root. It runs only the current reconstructed suites,
checks their input bindings and review bindings, and verifies preservation
of the 844 earlier report sources and seven published terminal-depth files.
It does not replay historical research suites or Lean.

The next component refines the deep-entry charge and tests whether finite
local word constraints and long-word injectivity can bound shallow entries.
Its recovery targets are documented in RECOVERY.md; they are not premises
of the present theorems. Research uses the current single integration
branch and separate directories, following the latest main-consolidation
policy in the repository AGENTS.md.
