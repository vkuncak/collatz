# Consecutive source cofactors and the next upper-bound certificate

Date: 8 December 2026. This checkpoint is stacked on
[PR #37](https://github.com/vkuncak/collatz/pull/37), exact published head
`6146085ec1b70d95f1de7d68700fbf9e4b517b67`.

The task is to turn the prescribed source into an upper bound on accumulated
shallow-entry charge. This continuation analyzes two concrete candidates:
a normalized potential for successive cofactors, and elimination across
several charged entries. It proves exact identities and reduced-height
bounds, but **does not establish the source-weight upper bound**.

The retained sufficient alternatives remain `W_(<=7)<=1500m` and
`W_(<=9)<=2100m`, under their respective ledgers and the full retained
critical central-endpoint contract. These classes differ; neither source
premise is proved. The original source, descent target, clock, prefix,
guards and horizon retain their meanings. Guards through q do not imply
a guard at q+1 or the full future endpoint.

## Results and their exact limits

| Result | What is proved | What remains missing |
|---|---|---|
| Shifted transport | With M_i=C_i-2^(S_i+7) and X_i=e_i-1/Gamma_i, a complete word gives M_b=3^k M_a+2^(S_a+7)T_G and X_b-X_a=T_G/(3^k Gamma_a). | Actualness does not force one sign of drift; the actual guarded base has both signs. |
| First departure from two | T_G vanishes exactly for all-two words. Its valuation is 2h+1 or 2h+2, determined by the first non-two valuation after h twos. | These incoming-state bits are not an occurrence bound. |
| Neutral residence | One guarded all-two run starting at slack at most nine has at most 24 valuations; after a complete charged block, at most 16. | The number of neutral runs and total charge are not bounded. |
| Reduced-height dichotomy | In the heavy-carry range, a nonneutral complete cutoff-nine word has normalized-ratio denominator greater than 3^k 2^(S_a+6), after exact reduction. Neutral words give ratio one. | A low-height normalized potential does not pay each positive charge under source-blind local hypotheses. |
| Exact source cancellation | An identity eliminating the incoming cofactor from the specified transported relations also removes the incoming source power. The rational-state statement has explicit formal-variable scope. | Separate source inputs, numerical cancellation and independent prefix information are not covered by that limitation. |
| Surviving coefficient lattice | With the incoming endpoint included, every pair is D=A M_a+2^(S_a+7)g z, where g is the gcd of the word constants. Primitive odd A removes only gcd(A,g). | This does not prevent numerical cancellation or produce a small reduced target with enough dyadic precision. |
| Guarded-window odd gcd | A 25-step guarded window from slack at most nine has total at most 49 and contains a valuation one. Including every intermediate endpoint removes every odd lattice divisor; later nested rows leave the integer lattice unchanged. After a completed charged block, the window is 17 steps with total at most 33. | Higher dyadic precisions remain information. Sparse endpoints, nonprimitive lattice coordinates and the final short window have explicit qualifications. |
| Explicit small-combination certificate | Every selected-guard actual combination with odd source coefficient satisfies B < 1672036692832000 H(r+2), where B is its guaranteed coefficient-minimum precision and H is its reduced bit height. Exact zero is handled separately. | Heavy charge has not been shown to produce a combination violating this inequality. |

Read the complete [normalized-potential proof](dynamics/NORMALIZED_COFACTOR_POTENTIAL.md)
and [elimination/lattice proof](arithmetic/ELIMINATION_LIMITATION.md),
the [guarded-window theorem](strategy/BOUNDED_ODD_GCD.md), and the
[small-combination certificate](arithmetic/SMALL_COMBINATION_CERTIFICATE.md).
The [next source step](NEXT_SOURCE_STEP.md) preserves the endpoint-filtered
scope and identifies the missing implication. The [provenance record](PROVENANCE.md)
separates prescribed-source data from altered-source controls.

## Verification

The four primary suites pass **116,455 exact assertions**: 15,345 dynamics,
10,025 elimination, 5,936 certificate and 85,149 bounded-window controls.
Ordinary proofs establish uniform statements; finite controls test
formulas and their boundaries. Independent review is recorded separately
in [REVIEW.md](REVIEW.md) and the aggregate [receipt](validation.json):
**26,901 separate controls** and 37 review input-hash bindings, plus four
bindings in the primary-source inspection record. Reruns are not counted
again. To reproduce the current aggregate:

    python research_directions/source-cofactor-relations-2026-12-08/validate.py

The 910-word envelope is an arithmetic control set, not a claim that every
word is a guarded charged block at one phase. Only the actual base
source is fully materialized. High-carry controls explicitly change the
source contract for the retained L, or replace the source power by a
non-source placeholder. They are not prescribed-source counterexamples.

The parent components and 948 preceding report sources are preserved.
No historical-suite replay, nonbase full trajectory, Lean replay,
external peer review, source-count theorem or Collatz proof is claimed.
Printed pages 241–242 of the inherited Yu input were directly rechecked
for the current substitution; this focused primary-source check is
recorded separately and is not a full-paper proof audit.

## Publication and report

The lead owns shared guidance, report, aggregate verification and Git.
Arithmetic, dynamics and independent review have separate subdirectories.
The mathematical sources will be frozen before report integration; the
compiled edition and its actual source snapshot are identified by the
[report reading guide](../../research_report/README.md).
Continue from the [repository checkpoint](../../CONTINUATION.md).
