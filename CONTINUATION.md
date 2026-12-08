# Current continuation checkpoint

Date: **8 December 2026 — source-contract tests and occupation criterion**.
Base: main at `abc7ae71ba8f1faf64fef0bebf50321d7aca5ab6`, after merged
[PR #26](https://github.com/vkuncak/collatz/pull/26).
Continuation branch: `research/source-contract-tests-2026-12-08`.

## Read first

The newest research component is
[source-contract tests](research_directions/source-contract-tests-2026-12-08/README.md).
Read its two proof notes, internal review, and validation record before
extending the aggregate-loss or finite-switch claims. It gives a new
conditional occupation criterion and an exact finite-pattern density,
not a uniform source-descent theorem.

The current integrated report remains the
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

## Results of the source-contract round

The declared progression, prefix, horizon, critical total, and no-suffix
central-band contract are preserved. The new component establishes:

1. An exact 53-term rotation calculation gives uniform bounds for the
   weights in the aggregate loss. On the feasible branch, failure of the
   strict loss test forces at least

       (180677/9000000)m - 66073559/3000000

   exposed checkpoints with `delta_i<=3`. Here `m=n-p` and the cut remains
   `q=p+floor(3m/4)`. These actual checkpoints all lie in `[N,17N)`.
   This is a necessary condition for failure, not a proved occupation
   upper bound. The effective sufficient criterion is to have fewer
   such checkpoints. In particular, `delta_i>=4` at every exposed
   checkpoint suffices when `m>=1098`.
2. At the single base member `r=4`, the actual word first fails the
   barrier at odd index 216, before the declared cut 263. The full
   progression has not been replayed. Its later members have
   astronomically large horizons.
3. Let `x_j` be the checkpoint after the certified sixteen valuations
   and `h(j)=(x_j+5)/2`. The map `h` is a bijective dyadic isometry in
   `j`. A `(1,2)/(2,1)` slot sends `h` to `(9h+epsilon)/8`.
   Every fixed length-`a` switch pattern therefore occurs on one class
   of `j` modulo `2^(3a)`; the union has relative natural density
   `4^(-a)`. Every such pair-prefix occurrence retains the original-target
   guards, with coefficient greater than 18 throughout the slots.
   This does not preserve a fixed
   full outside word or endpoint and does not construct a bad
   completion at the growing horizon.

The ordinary proofs and finite exact checks are separate. The frozen
report source hashes and formal artifacts were checked for integrity;
the historical Python research suites and Lean proofs were not replayed.
The new component has not been integrated into the report PDF.

## Next concrete decision

Read `reassess:contract` and `reassess:decoder` in the
[new chapter](research_report/sections/critical_reassessment.tex)
before expanding computation.

1. **Aggregate loss and occupation:** use the certified progression `r=4+2^54 j`, actual
   prefix `p=16` and `t=51`, `n=floor(17L/8)`, and critical total `s=U_n`.
   Parameter `k=9` declares the central band; the loss test fixes no suffix.
   At the predeclared candidate cut `q=p+floor(3(n-p)/4)`, seek either
   infeasibility for the full no-suffix class or a loss exceeding
   `c+2W/3`, with every stated feasibility hypothesis retained.
   The strict aggregate lower bound at this cut remains **unproved**.
   The new sufficient target is a source-dependent upper bound below
   the shallow-slack occupation threshold above, or another argument
   excluding its necessary visits to `[N,17N)`. A uniform estimate is
   needed: finite trajectory replay and the new conditional inequality
   do not provide that upper bound. The strict loss test also cannot
   hold if every exposed slack is at most three.

2. **Full-source arithmetic:** the fixed-base three-bit decoder is proved
   for declared `(1,2)/(2,1)` slots and fixed outside valuations. Seek a
   uniform symbolic restriction at growing slot length, using the
   prescribed source together with the outside word and endpoint, or a
   broader family with exhaustive coverage. The exact cylinder theorem
   rules out a uniformly forbidden fixed initial switch pattern across
   the whole progression. Its density cannot be substituted at a slot
   length depending on the parameter. Rejecting a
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
