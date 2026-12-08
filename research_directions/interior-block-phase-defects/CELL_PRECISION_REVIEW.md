# Independent review of the finite cell source-precision certificates

**Disposition: PASS. No mathematical blocker found.**

Reviewed producer:

- `approximation-round-drafts/root/verify_cell_precision.py`
- `approximation-round-drafts/root/cell_precision_receipt.json`

Frozen identities:

- Producer driver SHA-256: `4e968eeb5696073767dc905ed78298c533d5aac0b0605dbc67c765a314ef92ea`.
- Producer receipt SHA-256: `40f96d924037c24c471cb335572fe22af62212f49b78f574b768538f545e670e`.
- Shared benchmark SHA-256: `c96f9af357b3938215eb5e0339125a88ae8aa3f8d88e2bcc765208e7908e4afe`.

## Independent method

The audit script `review_cell_precision.py` does not import or call any
producer function. It reconstructs the residual source and original target,
replays the canonical trajectory from `N` to the normalized source `z`,
and independently decodes each actual prefix through its reported cut.

It reconstructs each candidate suffix by reversing its saved valuations
from the exact `Y`, checking integrality, positive oddness, exact valuations,
every original-target height guard, and every coefficient barrier. Thus the
candidate suffix is verified directly, rather than accepted solely because
it occurs in the shared benchmark.

At the preceding cut, the audit constructs the minimum forward and the
maximum **backwards**, with the recurrence

\[
S_i^+=\min\{U_i,S_{i+1}^+-1\}.
\]

This differs from the producer's closed formula. It then evaluates the
extremal words by direct rational trajectory composition from the prescribed
source, independently recovering their endpoints and numerator certificates.
All formal checkpoint height guards are checked directly in this evaluation.

For a feasible excluding cut, the same reconstruction verifies both current
extrema, their exact recorded values, their nestedness with the preceding
interval, and the exclusion sign. For an infeasible cut, it directly checks
the reported coefficient/remaining-total failure and the actual endpoint's
relation to the original target.

The independent audit completed **40,327 assertions** over all twelve
certificates. The full result is `cell_precision_independent_review.json`.

## Why the first-cut claims follow

Let `C_p` be the formal completion class with the actual prefix through odd
checkpoint `p`, fixed horizon and total, fixed suffix when specified, and
all original barriers. Then `C_(p+1)` is a subset of `C_p`. Its sharp endpoint
interval is therefore contained in the preceding sharp interval whenever
the class is nonempty.

For each reported first cut `p`, the independent audit proves that `C_(p-1)`
is feasible and that its exact interval contains `Y`. Every earlier class
contains this preceding class, so no earlier sharp interval or feasibility
test of the specified kind excludes `Y`. At cut `p`, either the class is
infeasible or its exact upper endpoint is below `Y`. This proves the stated
firstness without trusting a hard-coded expected cut or reusing the
producer's scan functions.

## Verified results

The carry indices refer to the frozen predeclared central cells. In each
entry, the bit count is the complete normalized-source precision `S_p+1`.

| `r,J` | No suffix: first odd cut / source bits / reason | Chosen nine-step suffix: first odd cut / source bits / reason |
| --- | --- | --- |
| `4,19` | `216 / 436 / infeasible` | `216 / 436 / infeasible` |
| `4,26` | `216 / 436 / infeasible` | `207 / 416 / upper loss` |
| `4,35` | `191 / 382 / upper loss` | `162 / 332 / upper loss` |
| `5,70` | `661 / 1331 / infeasible` | `661 / 1331 / infeasible` |
| `5,103` | `571 / 1164 / upper loss` | `546 / 1113 / upper loss` |
| `5,137` | `419 / 850 / upper loss` | `390 / 782 / upper loss` |

No first exclusion in this list comes from the lower endpoint. Every
preceding interval retains its candidate exactly, with no floating-point
decision. The upper-loss cuts retain actual source prefixes above the
original `N`; the infeasibility cuts are recorded as failures, not labelled
surviving prefixes.

## Scope and wording

The appropriate wording is **first exclusion at a complete odd-prefix cut
by these sharp interval or feasibility tests**, starting from the frozen
prefix-16 setting. The certificates do not claim minimal binary precision
among all censored source cylinders, optimality among all algorithms, a
uniform parameter-family theorem, or closure of all carry cells/totals.

The producer already states the corresponding restricted scope. Its local
suffix checks rely partly on the shared benchmark, but the independent
audit above supplies the full direct suffix verification. This is not a
blocker to the reported finite result.

The comparison with cell-local saturation is therefore sound: the formal
same-cell families retain the original observed prefix cylinder and can
match auxiliary residues, while substantially longer actual prefixes
exclude these particular cells. The finite costs are calibration data,
not an asymptotic lower bound on every possible source-dependent method.
