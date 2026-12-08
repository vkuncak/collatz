# Current continuation checkpoint

Date: **8 December 2026 — actual survivor constraints and the missing source cover**.
Current research branch: `research/source-cover-continuation-2026-12-08`.
Parent main baseline: `2276b243f2dfa5555e2abce3d4abfb1e8b108393`, after
[merged PR #29](https://github.com/vkuncak/collatz/pull/29).
The new component and this checkpoint record the continuation beyond that
baseline; its proposed changes use a branch and PR.

The current report integrates corrected research milestone
`f68baec71232d8c1e0fa90145a479cb24575f6b8` into a **367-page** edition.
Its source URLs are pinned to that snapshot, with historical logical
paths resolved to their exact archive locations. The preceding 352-page
PDF remains in the milestone; its metadata is archived under
`research_report/history/`. The component records the initial research
milestone and subsequent editorial direction correction separately.

## Read first

The latest research is
[actual survivor constraints and the missing source cover](research_directions/source-cover-continuation-2026-12-08/README.md).
Read its [canonical cap analysis](research_directions/source-cover-continuation-2026-12-08/cover/CANONICAL_CAP_COVERS.md),
[actual order theorem](research_directions/source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md),
[prime-support theorem](research_directions/source-cover-continuation-2026-12-08/source/SHALLOW_PRIME_SUPPORT.md),
[simultaneous escape theorem](research_directions/source-cover-continuation-2026-12-08/NEAR_TARGET_PRIME_ESCAPE.md),
and [integration review](research_directions/source-cover-continuation-2026-12-08/REVIEW.md).
The component has complete ordinary proofs and 1,294,252 finite exact
assertions. It supplies distinctness and the unit-equation zero/nonzero
split, but no actual qualifying cover or contradictory arithmetic upper
bound. Its proofs are integrated into Section 4, pp. 38–50; report compilation
and visual review have their own separate validation record.

Its immediate dependency is
[interrupted envelopes and stronger survivor conditions](research_directions/switch-defect-continuation-2026-12-08/README.md).
Read its [initial-envelope theorem](research_directions/switch-defect-continuation-2026-12-08/family/ENVELOPE_EXCLUSION.md),
[interrupted-envelope theorem](research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md),
[occupation and return-span theorem](research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md),
and [integration review](research_directions/switch-defect-continuation-2026-12-08/REVIEW.md)
before extending their claims. They retain the exact existing contract
and allow arbitrary early pair-language exits, and then interrupted caps,
within explicitly stated cumulative bounds. Their actual-source coverage
remains unproved. The notes and their complete proofs are integrated into
Section 3 of the current report; the source component remains frozen.

The report gives the endpoint exclusions an opening technical part:
[growing switch exclusion](research_report/sections/growing_switch_exclusion.tex)
and [interrupted envelopes](research_report/sections/interrupted_envelopes.tex).
Read the exact contracts, attained maxima, effective thresholds, and formal
asymptotic boundaries before the revised remaining-coverage plan in
[critical reassessment](research_report/sections/critical_reassessment.tex).
The [earlier consequence analysis](research_report/RESULT_WEIGHT_ANALYSIS.md)
records the preceding growing-pair edition's emphasis and limits.

The earlier growing-pair research component is
[occupation and switch extensions](research_directions/occupation-and-switch-extensions-2026-12-08/README.md).
It proves a uniform central-band exclusion for sufficiently long initial
switch blocks with every remaining completion allowed, an explicit
source-dependent description bound, and necessary signed-return counts.
Its generic occupation counterfamily changes the starting source and is
not a counterexample to the prescribed-source contract.

Its frozen immediate dependency is
[source-contract tests](research_directions/source-contract-tests-2026-12-08/README.md).
Read its two proof notes, internal review, and validation record before
extending the aggregate-loss or finite-switch claims. It gives a new
conditional occupation criterion and an exact finite-pattern density,
not a uniform source-descent theorem.

The current edition is the
[367-page report PDF](research_report/collatz_ordinal_report.pdf), dated 8 December 2026.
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

The current reader route is:

1. [The uniform growing-family endpoint theorem](research_report/sections/growing_switch_exclusion.tex), Section 2, pp. 15–25. The effective exclusion is Theorem 2.3 on p. 18.
2. [Cumulative and interrupted envelopes](research_report/sections/interrupted_envelopes.tex), Section 3, pp. 26–38. The interrupted exclusion and restart budget are Theorem 3.6 and Corollary 3.7 on p. 31; stronger occupation and sign changes are on pp. 33–35.
3. [Actual survivor constraints](research_report/sections/source_cover_progress.tex), Section 4, pp. 38–50. Actual order is Theorem 4.1/Corollary 4.2, pp. 39–40; the interrupted score is Theorem 4.7, p. 44; prime escape and support are Theorems 4.11 and 4.14, pp. 47 and 49.
4. The foundations, established reductions, [classical source connections](research_report/sections/classical_connections.tex), and [real/complex extensions](research_report/sections/complex_extensions.tex), with their separate scopes.
5. [The revised remaining-proof decision](research_report/sections/critical_reassessment.tex), Section 38, pp. 245–254; the current coverage contract is Section 38.6, p. 250.

Use their TeX labels and current compiled locations rather than page
numbers copied from an older edition. The preceding 352-page, 337-page, and 321-page
editions and the 305-page report dated 7 December 2026 are preserved in Git history;
their validation and README records are archived under `research_report/history/`.

## Repository organization and replay

The root reading route is `README.md`, `CONTINUATION.md`, and `AGENTS.md`.
The [historical archive](historical/README.md) holds 150 earlier root
documents, cycle drivers, verification receipts and logs, and the old
one-page overview. Every relocated file retains its original bytes and
has an explicit entry in [relocations.json](historical/relocations.json).
The former `research_overview/`, `output/`, and root verification directories
are retired; the current report has no dependency on the old overview.

Run `python research_report/check_sources.py` for the 767 frozen research
sources and 188 formal-artifact hashes, and `python tools/check_historical.py`
for archive integrity and preserved receipt bindings. Run old cycles only
through `python tools/replay_historical.py --cycle 12` (or another cycle
number); it reconstructs the original pinned layout in an isolated export.
The cleanup's [fresh cycle-12 replay](historical/replay_validation.json)
passed 31 test groups and three experiment jobs. It was separate from the
new research round and did not rebuild Lean or overwrite historical evidence.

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

The growing-family result demonstrates two complementary routes.
Extend deterministic endpoint optimization to further classes and prove
their coverage, or constrain the full prescribed source where the relaxed
class still admits the required endpoint. A source-dependent approximation
or cofactor estimate is useful when it proves a quantitative loss,
incompatibility, or another sufficient crossing condition. A new source-bit
estimate is not a prerequisite for progress when a formal family maximum
already excludes every source-compatible completion.

## Results of the actual-source cover continuation

The [new component](research_directions/source-cover-continuation-2026-12-08/README.md)
retains every existing source, target, prefix, horizon, feasibility, critical
total, and no-suffix band hypothesis. Its main results are:

1. **Exact cover diagnostics.** Every valid even cap splits into eligible
   adjacent pairs. Maximum capped capacity equals twice the maximum
   matching size of the resulting path, and is at least
   `max(0,d-E_0-E_1-1)`, where `d=floor(3m/4)`. Full-prefix partitions
   have an optimal longest-block greedy rule when they exist, but one
   locally invalid pair can prevent every such partition. A linear
   dynamic program optimizes the full interrupted score, including both
   start parities and the mandatory final gap. Capacity alone does not
   pay restart costs. The existing formal slack-one central-band family
   fails this score; its actualness is not asserted.
2. **Actual order rigidity and distinctness.** For an actual segment
   above `N` of length at most `h` and total valuation at most `T`,
   `(3N)^10 >= h^10 T^133` makes every actual state comparison agree
   with its multiplicative coefficient comparison. The inherited Rhin
   estimate supplies the separation. The retained contract satisfies the
   budget via `S_h<4L` and `N>L(4L)^14`. All actual checkpoints are
   distinct; prior coefficient sign-change counts now give strict
   extrema of the selected shallow-visit subsequence. A substitute-source
   construction has arbitrarily many extrema with only two return types;
   no generic growing return alphabet follows.
3. **Prime support must grow.** Let `sigma_sh(r)` count distinct primes
   across all `y_i+1` at selected shallow visits. Short nonzero-defect
   returns, distinctness, and the published Beukers--Schlickewei theorem
   give

       sigma_sh(r) > (3r-866)/32,
       sigma_sh(r) >= max(0,floor((3r-866)/32)+1).

   In particular `sigma_sh(r)>=floor(r/16)` for every nonbase certified
   parameter. The union is counted, not each individual state. A contrary
   source bound `sigma_sh<=sigma_0` would exclude the band when
   `3r>=32 sigma_0+866`; no such upper bound is established.
4. **Many visits escape growing prime pools.** For any fixed finite set
   `C` of positive odd rational centers at least one, an explicit constant
   `R_C` and an exact finite inequality bound the number `U(C,S)` of
   shallow visits whose shifted numerator is not `S`-smooth for any center.
   If the prime pools vary with `m` and `2^(16|S_m|)=o(m)`, then

       liminf U(C,S_m)/m >= 233093/[9000000(R_C+1)] > 0.

   Here `C` is fixed, and the limit is along actual loss failures with
   `m` tending to infinity. For `C={1}`, `R_C=7`. The pools may be chosen
   after the trajectory. This rules out small-pool coverage of a survivor;
   it does not supply that coverage from the source.

The four current suites pass **1,294,252 exact assertions**, with independent
internal assistant mathematical reviews and separate uniform written
proofs. The validation checks all 745 prior frozen source hashes and 188
historical formal-artifact hashes. No historical suite or Lean proof was
replayed in this round. The base actual trajectory check retains its
known barrier failure at index 216; no nonbase full orbit was materialized.
The later report integration preserves all 745 prior bindings and adds
the 22 new component files, for 767 frozen research sources. It preserves
all 1,058 prior labels, 297 statement blocks, and 276 proof environments.
Its compiled theorem locations and PDF checks are in the report validation.

## Results of the interrupted-envelope continuation

The [new component](research_directions/switch-defect-continuation-2026-12-08/README.md)
contains complete proofs, exact finite controls, independent internal
assistant reviews, and a reproducible validation driver. Its results are:

1. **Arbitrary initial valuations under a cumulative cap.** Put
   `Delta=U_p-t`. At every exposed position require
   `S_(p+h)<=t+D+ceil(3h/2)`, with `0<=D<=Delta-1`. The exact formal
   maximum is attained; no finite valuation alphabet or suffix is fixed.
   The source-sized maximal allowance is
   `D_max=floor((L+18)log_2(3))-L-59 >= (L-65)/2`. Every such family is
   below the central band once

       q_env(m)=ceil((36341(m-1)+2270000)/108477)

   pairs of positions are capped. The cap need not describe pair words.
   This fits before the declared cut for `m>=550`, hence every nonbase
   progression member. At `D=0`, the old smaller threshold already
   excludes this larger family. The sharp formal asymptotic boundary
   remains `q=m/3` with only near-completions claimed below it.
2. **Interrupted or delayed cumulative caps.** On disjoint even intervals
   `(a_j,a_j+2q_j]`, require every local cumulative value to satisfy
   `S_(a_j+h)<=U_(a_j)-1+ceil(3h/2)`. The exact normalized residual
   contribution of one capped interval is
   `10 f_(a_j)(1-(8/9)^q_j)<10`; arbitrary intervening and trailing
   valuations remain allowed. For `J` intervals with `K` capped
   positions and `G` nonempty complementary intervals, a sufficient
   exclusion is

       108477K >= 72682(m-1)+1530000J+60000G+2950000.

   In particular, for `m>=3049`, partitioning the first
   `K=2 floor(3m/8)` remaining positions into at most `floor(m/200)`
   adjacent even blocks proves exclusion if every block obeys its cap.
   All nonbase members have `m>=3084`. A two-block formal witness exits
   every allowed single initial cap at position `p+13` while belonging
   to the newly excluded collection. No actual partition theorem is
   asserted. For a specified sublinear number of intervals, the formal
   coverage boundary is `K=2m/3`; there is no common eventual cutoff
   over all unspecified little-o schedules.
3. **Stronger necessary occupation and coefficient sign changes.** If
   `E_v` counts exposed checkpoints with `delta_i<=v`, every feasible
   failure of the strict loss test satisfies

       8E_0+4E_1+2E_2+E_3
         > (233093/600000)m - 324055155/1000000,
       E_3 > (233093/9000000)m - 21603677/1000000.

   The all-four-bit sufficient cutoff improves from `1098` to `835`.
   The weighted result transfers to actual visits to `[N,3N)`,
   `[N,5N)`, `[N,9N)`, and `[N,17N)`. A universal affine separation
   bound charges every signed return by its length; summing over the
   full return sequence gives the necessary sign-change count

       V >= max(0, floor((16151369/196308000000)m
                         - 3004089041/21812000000)).

   These are strengthened lower bounds. The required contrary
   prescribed-source upper bound remains open.
4. **The old initial-block threshold cannot be transferred to scattered counts.**
   For `m>=349`, the formal profile `S_i=U_i-1` at new nonterminal
   positions ends inside the real central band and has more disjoint
   switch slots than the old initial-block threshold. It is not asserted
   to have an integral endpoint or the prescribed-source congruence.
   A final-only cap also permits division frontloading and cannot replace
   the hypothesis at every prefix.

That round's four finite suites pass 56,877 exact assertions;
the independent rerun of one suite is not double-counted. The milestone
research validation preserved the then-current 724 source hashes and
188 historical formal-artifact hashes without replaying historical suites.
The later report integration preserves those 724 hashes and adds the 21
new component files, for 745 frozen sources. All preceding component
receipts remain unchanged. The separate cleanup replay described above
does not alter the frozen research round's scope. No Lean rebuild occurred.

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
Both research rounds are now integrated into the report's opening
technical part; their original sources and receipts remain frozen.

## Results of the occupation and switch extension round

The complete proofs and scope distinctions are in the new component.
The main conclusions are:

1. **A growing switch family is excluded from the critical central band.**
   Put `q_*(m)=ceil((36341(m-1)+1545000)/108477)`. If the continuation
   after the certified prefix starts with `q_*(m)` consecutive
   `(1,2)/(2,1)` slots, every positive formal completion respecting
   total `s=U_n` and all barriers ends below the declared band. No
   suffix is fixed. This uses an attained maximum over the whole
   family. For every progression member `j>=1`, the required
   `2q_*(m)` odd positions fit before the existing cut. The exact
   asymptotic threshold of this formal endpoint method is `m/3`
   slots; below it by a fixed margin, formal near-completions remain
   available without a full source assertion.
2. **Constant-switch descriptions must grow with the source.**
   If an actual slot prefix has `Q` slots and `R` constant-switch runs,
   with `Q<=2L`, then `55+3Q<55[6*10^16(r+1)]^R`.
   In particular `r>=50(R+1)^2` implies `Q<3^(r-1)`.
   This is a corollary of the prior late repetition theorem, retaining
   its preceding-prefix cost. Growing run count can satisfy it;
   no unconditional decoder rejection is obtained.
3. **A survivor must have many short signed returns.** Define

       g_*(m) = max(0,ceil(2825881*m/477000000 - 69073559/3000000)).

   Between shallow visits `delta_i<=3`, at least `g_*(m)` consecutive
   return gaps have at most 52 odd steps and 86 divisions. Their log
   coefficient changes have absolute value greater than `1/61`.
   The whole return sequence must change sign at least
   `max(0,ceil(g_*(m)/243)-1)` times. Both signs also have explicit
   linear lower counts. A contrary source-dependent upper bound would
   exclude the original central band; that upper bound remains open.
4. **Generic near-target restrictions do not supply that upper bound.**
   At the same targets `N=2^L-1`, other actual sources can have at least
   `floor(L/4)+1` distinct odd checkpoints in `[N,5N)`, each escaping
   every shift in any specified fixed center/prime dictionary. The
   construction has an explicit sufficient cutoff. It does not use
   `z_r`, the certified prefix, the full later horizon, or the terminal
   cell. It limits a generic argument without refuting one using the
   actual residual source.

The base calibration distinguishes discrete and real endpoints: at `r=4`,
123 initial pair slots put the maximum below every admissible odd central
endpoint; 124 put it below the real band, while the uniform formula gives
125. These formal-family exclusions are separate from the actual
trajectory's failure at odd index 216.

Ordinary proofs, exact finite controls, and independent internal assistant
reviews are recorded separately. Earlier components and receipts and
historical formal artifacts remain unchanged. The preceding 337-page
edition made this theorem its principal new result; the current edition
retains it in Section 2 and extends it in Section 3.

## Next concrete decision

Read the [new actual-survivor constraints](research_directions/source-cover-continuation-2026-12-08/README.md)
first, then `grow:section` in the [opening theorem chapter](research_report/sections/growing_switch_exclusion.tex),
then `reassess:contract` and `reassess:decoder` in the
[revised assessment](research_report/sections/critical_reassessment.tex)
before expanding computation.

The next missing bridge is now specific: force a qualifying interrupted
score from the actual source, or contradict the necessary weighted
occupation, selected actual extrema, or prime-support conditions. The
full-prefix partition criterion can fail at one local pair; the interrupted
score is the more flexible target. Replaying the exact cover algorithms on
one input does not prove a uniform source theorem. Distinctness and the
unit-equation degeneracy split have now been supplied; prime coverage or a
contrary support upper bound remains missing. Do not repeat the settled
envelope maxima, cover optimization, or generic distinctness argument.

1. **Aggregate loss and occupation:** use the certified progression `r=4+2^54 j`, actual
   prefix `p=16` and `t=51`, `n=floor(17L/8)`, and critical total `s=U_n`.
   Parameter `k=9` declares the central band; the loss test fixes no suffix.
   At the predeclared candidate cut `q=p+floor(3(n-p)/4)`, seek either
   infeasibility for the full no-suffix class or a loss exceeding
   `c+2W/3`, with every stated feasibility hypothesis retained.
   The strict aggregate lower bound at this cut remains **unproved**.
   The current sufficient target is a source-dependent upper bound below
   the strengthened four-level or shallow-slack occupation threshold
   from the interrupted-envelope continuation, or another argument
   excluding its necessary visits to `[N,17N)`. A uniform estimate is
   needed: finite trajectory replay and the new conditional inequality
   do not provide that upper bound. The strict loss test also cannot
   hold if every exposed slack is at most three.
   A further alternative is an upper bound violating the new full-span
   actual selected-extrema count or the earlier short-return requirements.
   A finite return dictionary does not supply the phase-unit theorem's
   fixed-prime coverage: the generic counterfamily
   rules out deriving it from actualness, distinctness, and bounded
   height alone, and a two-type actual family permits linearly many turns.
   Any prime-support or shifted-coverage estimate must contradict the new
   explicit lower bounds; the source's arithmetic shape alone is not such
   an estimate. A direct complete-word cylinder test at a shallow
   return still requires at least `(L-65)/2` preceding parameter bits.

2. **Further family exclusions and full-source arithmetic:** the fixed-base three-bit decoder is proved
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
   The initial pair language has now been excluded from the critical
   central band at the explicit growing threshold `q_*(m)`, with all
   remaining completions permitted. Do not repeat that settled case.
   Some earlier exits are now included by the cumulative-envelope families,
   and further exits by interrupted caps with an explicit restart cost.
   The next useful extension must prove membership in a qualifying cover,
   handle paths that violate those cumulative conditions too often, or
   give another exhaustive controlled family. The old initial-block
   threshold cannot be applied to the same number of scattered slots,
   by the new formal counterfamily. The prior
   source-dependent run-count corollary still permits arbitrary growing
   complexity and does not supply the missing cover.

3. **Require the transfer:** an approximation result must imply one of
   these exclusions or a separately stated sufficient crossing condition.
   Stop if the argument only reproduces a determinant identity, shifts
   the source-size cost, or linearly replays the actual trajectory.
   Retain adaptive inverse certificates and constructive sparse
   compression as conditional alternatives with their own explicit gates.

A complete critical-total central-band theorem would still leave other
carry bands, lower totals `n<=s<U_n`, and other residual parameters.
The long initial-pair theorem already includes every compatible suffix
within its family. Any future argument fixing a suffix must separately
establish the suffix coverage required by its broader conclusion.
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
