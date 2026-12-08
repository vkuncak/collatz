# Current continuation checkpoint

Date: **8 December 2026 — integrated report and critical reassessment**.
Base: main at `889c305c6e374eb08fbaaa14d634e47f39a1301b`, after merged
[PR #23](https://github.com/vkuncak/collatz/pull/23),
[PR #24](https://github.com/vkuncak/collatz/pull/24), and
[PR #25](https://github.com/vkuncak/collatz/pull/25).
Integration branch: `docs/integrated-report-reassessment-2026-12-08`.

## Read first

The current deliverable is the
[321-page report PDF](research_report/collatz_ordinal_report.pdf), dated 8 December 2026.
Its [README](research_report/README.md),
[source manifest](research_report/source_manifest.json), and
[validation record](research_report/report_validation.json)
identify the edition, pinned research snapshot, and checks actually run.

The user requested integration of the related work, complex explorer, and
recovered material, followed by an assessment of the mathematical content
before looking at the designated immediate plan. The
[reassessment component](research_directions/report-reassessment-2026-12-08/README.md)
preserves all first-pass memos, their hashes, the synthesis frozen before
comparison, the later comparisons, and exposure limitations.
This is internal assistant review, not external peer review or formal
verification.

The integrated chapters are:

1. Section 32 (p. 182): [Classical literature and exact source connections](research_report/sections/classical_connections.tex).
2. Section 33 (p. 187): [Real and complex extensions](research_report/sections/complex_extensions.tex).
3. Section 35 (p. 203): [Critical reassessment and revised next research decision](research_report/sections/critical_reassessment.tex).

Use their TeX labels and current compiled locations rather than page
numbers copied from an older edition. The 305-page report dated
7 December 2026 is preserved in Git history; its validation and README
are archived under `research_report/history/`.

## Current research priority

**Force an actual original-target coefficient crossing inside the proved
safe budget.** For `N=2^L-1` and `L>=14`, the conservative available odd-count
budget is

    K_safe(L) = 2^floor((10L-133)/143).

The report proves that a first crossing with odd count `s<=K` gives descent
when `2^133 K^143 <= (3N)^10`. It does not prove the crossing exists within
that budget. Any fixed polynomial crossing bound in `L` would suffice
eventually; finite exceptions and the applicable guards still require proof.

The fixed `4L` tail-balance/carry problem is a stronger sufficient target
and remains the best-developed concrete test. The old plan already states
the broader budget and polynomial alternative. This revision changes
priority and the acceptance criteria for new estimates, not the
underlying established descent implication.

The next mechanism should constrain the full prescribed source.
Ordered-block arithmetic has the clearest endpoint transfer. A
source-dependent approximation or cofactor estimate is useful to this
objective when it proves a quantitative loss, incompatibility, or
another stated sufficient crossing condition.

## Next concrete decision

Read `reassess:contract` and `reassess:decoder` in the
[new chapter](research_report/sections/critical_reassessment.tex)
before expanding computation.

1. **Aggregate loss:** use the certified progression `r=4+2^54 j`, actual
   prefix `p=16` and `t=51`, `n=floor(17L/8)`, and critical total `s=U_n`.
   Parameter `k=9` declares the central band; the loss test fixes no suffix.
   At the predeclared candidate cut `q=p+floor(3(n-p)/4)`, seek either
   infeasibility for the full no-suffix class or a loss exceeding
   `c+2W/3`, with every stated feasibility hypothesis retained.
   The identity is proved; this strict lower bound and the proposed cut
   are **unproved**. A uniform aggregate estimate is needed: exposing
   `o(n-p)` individual coordinates cannot create linear-scale loss.

2. **Full-source arithmetic:** the fixed-base three-bit decoder is proved
   for declared `(1,2)/(2,1)` slots and fixed outside valuations. Seek a
   uniform symbolic restriction on the prescribed source's forced
   pattern, or a broader family with exhaustive coverage. Rejecting a
   chosen switch family is not enough. If a half-unit family already
   lies strictly above its integer candidate, its base gap excludes it
   without decoding; reprocessing those examples may add no restriction.

3. **Require the transfer:** an approximation result must imply one of
   these exclusions or a separately stated sufficient crossing condition.
   Stop if the argument only reproduces a determinant identity, shifts
   the source-size cost, or linearly replays the actual trajectory.
   Retain adaptive inverse certificates and constructive sparse
   compression as conditional alternatives with their own explicit gates.

A critical-total central-band theorem would still leave other carries,
all compatible suffixes, every `n<=s<=U_n`, and other residual parameters.
The established carry/guard equivalence uses `r>=4` and `n<=3L-2`.
It cannot be extended to longer horizons without new estimates.

Descent of every residual `N_r` below its own starting value is distinct
from universal coverage. It does not alone establish convergence of the
residual family, since a smaller endpoint can leave that family.

## Source-dependent approximation account

The previous task remains available as a supporting route:

    2^(6+b+E_i) C_i
      = 2^(6+b) P_i + (3^(L+2)+c_r) D_i,
    L = 2*3^r+1.

Here `z=(3^(L+2)+c_r)/2^(6+b)` is the normalized residual source,
`P_i/D_i` is the reduced chronological completion, and
`2^E_i C_i=P_i+zD_i` is the intrinsic source account. Preserve the original
target `N=2^L-1` separately from `z`. Eliminating `z` between two accounts
only recovers the existing determinant identity.

Entry points:
[approximation changes](research_directions/approximation-height-diagnostics/APPROXIMATION_CHANGES.md),
[finite-center escape](research_directions/phase-dictionary-units/FINITE_CENTER_ESCAPE.md),
[interior blocks](research_directions/interior-block-phase-defects/INTERIOR_BLOCKS.md),
and the [earlier source-selection plan](research_report/sections/source_selection_next.tex).
The existing shared benchmark is complete; recreating it is not a new
research milestone.

## Missing proofs from the interrupted session

The [recovery record](research_directions/session-recovery-2026-12-08/RECOVERY.md)
and [verbatim progress notes](research_directions/session-recovery-2026-12-08/progress-notes.md)
preserve the user's supplied material. The supplied PDF was byte-for-byte
identical to the repository's 305-page report.

The late notes announce an explicit `r>=30` every-checkpoint result,
a variable-prime support-weight bound, and residual constructions with
two separated resets. Their complete statements and proofs were not
found in the recovered sources. **Do not use them as premises.**

The proved two-parameter reset has one nonzero reset and is not asserted
to have the residual source form. Qualitative fixed-dictionary escape
has an ineffective cutoff; the stated finite-prefix bounds must not be
upgraded to an explicit every-index result. A cofactor lower bound alone
does not exclude arbitrarily large powers of 19. Recovery is useful if
the result meets a declared downstream exclusion, not merely because an
earlier progress note announced a numerical cutoff.

## Literature and complex explorer

The [four-paper and interpolation review](research_directions/related-work-dyadic-holomorphic-2026-12-08/README.md)
is now integrated into the report. It preserves the inverse-series
rationality direction, the 1994/1996 clock distinction, rational-cycle
source congruences, and the extra terminal oddness bit. The prescribed
Mersenne source is the least cylinder representative potentially
exceptional in Lagarias's Theorem E, when its separate horizon hypothesis
applies. The report's own safe crossing theorem already handles the
offset in its stated budget.

Open [complex-explorer/index.html](complex-explorer/index.html) locally.
Its [README](complex-explorer/README.md) explains zooming, panning, orbit
inspection, and editing `EXPLORER_CONFIG`. The report includes two
reproducible images from the actual JavaScript kernel. Threshold
crossings and finite orbit classifications are not proofs of escape;
the published analytic strategies leave major additional hypotheses.

The explorer's [validation record](complex-explorer/VALIDATION.md) gives
its original numerical and interaction checks, including the limitation
that a browser layout preview was unavailable. This report revision
renders and inspects the PDF figures; it does not claim a new interactive
browser test.

## Session and repository operations

Follow [AGENTS.md](AGENTS.md). Keep complete research statements, proofs,
limitations, and verification records in the repository. After committing,
use concise chat updates linking the checkpoint. This does not delete
chat history or guarantee a reset of conversation-length limits.

Use branches and PRs; verify remote commits and do not merge without
authorization. No credential is stored here. Later sessions must use
their available authorized connection. The current report validation
distinguishes source-integrity checks from historical research or Lean
suite replays.
