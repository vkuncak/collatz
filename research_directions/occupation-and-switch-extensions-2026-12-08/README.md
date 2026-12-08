# Occupation, signed returns, and growing switch prefixes

Date: 8 December 2026.
Research baseline: `81b9d1d63d1ec969c6fcbf0633e3c300237d70cd`.
Continuation: `research/source-contract-tests-2026-12-08`, draft PR #27.

This round continues the remaining proof obligations in the
[source-contract checkpoint](../source-contract-tests-2026-12-08/README.md).
Its main advance is a **uniform central-band exclusion for an entire
growing family of initial switch blocks, with every remaining completion
allowed**. It also proves a source-dependent switch-description bound,
stronger necessary return conditions for a survivor, and an actual
counterfamily delimiting the generic occupation approach.

The required uniform coefficient crossing remains open. No result here
proves that all actual candidate words belong to the excluded family.

## Results

| Result | Established conclusion | Remaining obligation |
| --- | --- | --- |
| [Long switch exclusion](LONG_SWITCH_EXCLUSION.md) | After the certified prefix, `q_*(m)=ceil((36341(m-1)+1545000)/108477)` initial `(1,2)/(2,1)` slots put every formal completion below the critical central band. Every compatible suffix is included. | Actual survivors may leave this pair language earlier; no exhaustive cover is proved. |
| [Growing switch complexity](GROWING_SWITCH_COMPLEXITY.md) | If `Q` actual slots have `R` constant-switch runs and `Q<=2L`, then `55+3Q<55[6*10^16(r+1)]^R`. If `r>=50(R+1)^2`, then `Q<3^(r-1)`. | Arbitrary patterns may have growing run count; this is a description restriction, not an unconditional rejection. |
| [Short returns and sign changes](RETURN_DICTIONARY_AND_SIGN_CHANGES.md) | A feasible central-band survivor has linearly many returns of at most 52 odd steps and linearly many coefficient-direction changes between shallow visits. | A source-dependent upper bound violating those necessary conditions is still missing. |
| [Generic occupation obstruction](GENERIC_OCCUPATION_OBSTRUCTION.md) | At the same Mersenne targets, other actual sources can have linearly many distinct near-target checkpoints, each escaping every shift in any fixed finite center/prime dictionary. | These sources do not retain the prescribed residual source or full contract; the full-source arithmetic remains essential. |

## The new endpoint exclusion

Retain `r=4+2^54*j`, `N=2^L-1`, the certified prefix `p=16,t=51`,
`n=floor(17L/8)`, critical total `s=U_n`, and the predeclared central
band. Put `m=n-p`. For `q` initial pair slots, the exact maximum offset
over every remaining positive, barrier-respecting valuation word is

    C_q = 7 Lambda - (20/3) Lambda (8/9)^q
          + (Gamma/3) H_tail.

The proof attains this maximum formally and places it below the band's
lower edge when `q>=q_*(m)`. The sufficient slope is approximately
`0.3350111 m` slots, or `0.6700222 m` individual odd positions.
For every nonbase member of the progression, these positions fit before
the existing three-quarter cut.

The formal threshold is asymptotically exactly `m/3` slots. Above that
fraction by a fixed margin, the entire formal family lies below the band.
Below it by a fixed margin, every pattern has formal near-completions
in one common admissible carry cell. Those near-completions carry no
claim of a full source filter or exact endpoint equality.

At `r=4`, the new maximum excludes all admissible odd central endpoints
from 123 slots, while the real interval is excluded from 124 slots.
The conservative uniform formula gives 125. This finite calibration is
separate from the actual infeasibility at odd index 216 recorded earlier.

## Why the occupation argument is still open

The occupation lower bound now forces short returns from a fixed finite
dictionary and frequent changes between expansion and contraction. Those
implications retain the full prescribed source and original target.
However, finite return maps do not imply fixed-prime support of their
state-dependent shifted numerators. Directly testing a return at its
actual location still charges the preceding word's linear source precision.

The counterfamily makes the missing implication concrete: actualness,
distinctness, the same Mersenne target, and escape from every fixed phase
dictionary can coexist with many near-target visits. It changes the source
and does not establish the contract's later horizon or endpoint. A useful
next estimate must use the additional prescribed-source conditions.

## Proof status, review, and reproduction

Uniform statements have written ordinary mathematical proofs. The
switch-description bound is explicitly a corollary of the prior late
repetition theorem, with its prefix-height cost retained. No unrecovered
claim is used.

The independent internal reviews cover [long switches](LONG_SWITCH_REVIEW.md),
[switch complexity](SWITCH_COMPLEXITY_REVIEW.md),
[returns](RETURN_REVIEW.md), and [occupation](OCCUPATION_REVIEW.md).
See [REVIEW.md](REVIEW.md) for integration review and
[validation.json](validation.json) for completed checks and source hashes.
These are assistant reviews, not external peer review or Lean verification.

Run from the repository root:

```sh
python research_directions/occupation-and-switch-extensions-2026-12-08/verify_long_switch.py
python research_directions/occupation-and-switch-extensions-2026-12-08/verify_returns.py
python research_directions/occupation-and-switch-extensions-2026-12-08/verify_occupation.py
python research_report/check_sources.py
```

The first three commands check new finite premises and examples. The last
checks frozen source and historical formal-artifact integrity; it does not
replay the historical research or Lean suites. Earlier component files and
receipts retain their contents, and the report PDF keeps its existing
edition. Remaining obligations are in [CONTINUATION.md](../../CONTINUATION.md).
