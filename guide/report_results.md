# Report result register

The input graph of the 13 December report contains **192 TeX files**, **544 statement environments** and **520 proof environments**. Definitions, examples and remarks are included among statements; these counts are not theorem or verification counts.

This index preserves names, labels and source locations. [report_results.json](report_results.json) additionally contains the complete original TeX of every indexed statement and proof, at the baseline commit. It does not promote conditional implications, observations or definitions to unconditional theorems. Read the surrounding source for notation and hypotheses.

## sufficient arithmetic

[Complete source](../research_report/sections/sufficient_arithmetic.tex).

- **Lemma: Least dyadic lift and canonical representative.** `smerger:projection`.
- **Theorem: Unbounded one-run merger family.** `smerger:runfamily`.
- **Corollary: Exact density of the proved rule union.** `smerger:rundensity`.
- **Proposition: Nonempty intersections at every length.** `smerger:crtintersection`.

## sufficient expanding

[Complete source](../research_report/sections/sufficient_expanding.tex).

- **Theorem: Exact cylinders for arbitrarily many expanding returns.** `sufficientexpanding:cylinders`.
- **Theorem: Five explicit expanding-endpoint merger families.** `sufficientexpanding:mergers`.

## sufficient ascent

[Complete source](../research_report/sections/sufficient_ascent.tex).

- **Proposition: The free-digit threshold.** `sufficientascent:baseline`.
- **Proposition: The exact ambient-count requirement.** `sufficientascent:transfer`.
- **Proposition: Initial odd runs limit uniform growth exponents.** `sufficientascent:obstruction`.

## residual inverse

[Complete source](../research_report/sections/residual_inverse.tex).

- **Theorem: Odd-inversion barrier near the least member of $S$.** `sresidual:depth`.
- **Theorem: An unbounded inverse family in the residual class.** `sresidual:family`.
- **Corollary: Intersection at every expanding depth.** `sresidual:intersection`.

## residual exits

[Complete source](../research_report/sections/residual_exits.tex).

- **Theorem: A descending refinement of every exit word.** `sufficientresidualdynamics:refinements`.
- **Proposition: A necessary post-exit merger length.** `sufficientresidualdynamics:length`.

## growing switch exclusion

[Complete source](../research_report/sections/growing_switch_exclusion.tex).

- **Lemma: Uniform finite-block calibration.** `grow:finite-rotation`, `grow:rotation-bounds`.
- **Theorem: Sharp maximum of the growing switch family.** `grow:sharp-maximum`, `grow:maximum`, `grow:maximum-loss`.
- **Theorem: Uniform central-band exclusion.** `grow:effective-exclusion`.
- **Corollary: Restriction on an actual critical survivor.** `grow:actual-restriction`.
- **Corollary: The exclusion precedes the declared cut.** `grow:declared-cut`, `grow:cut-bound`.
- **Lemma: Uniform rotation averages.** `grow:uniform-rotation`, `grow:uniform-remainder`.
- **Theorem: Both sides of the formal one-third threshold.** `grow:one-third`, `grow:formal-near`.
- **Proposition: Source-dependent constant-run cost.** `grow:run-complexity`, `grow:run-bound`.
- **Proposition: Short returns and changes of coefficient sign.** `grow:return-switches`, `grow:sign-counts`.
- **Proposition: Actual near-target paths escaping a fixed dictionary.** `grow:occupation-obstruction`.

## interrupted envelopes

[Complete source](../research_report/sections/interrupted_envelopes.tex).

- **Proposition: Clipped attained maximum.** `envnew:clipped-maximum`, `envnew:clipped-formula`.
- **Theorem: Closed maximum with a source-sized allowance.** `envnew:initial-maximum`, `envnew:initial-maximum-formula`, `envnew:initial-loss`.
- **Theorem: Uniform exclusion for every allowed initial cap.** `envnew:initial-exclusion`.
- **Corollary: Necessary exit and the declared cut.** `envnew:initial-exit`, `envnew:necessary-cap-exit`.
- **Theorem: Attained maximum over an interrupted family.** `envnew:interrupted-maximum`, `envnew:interrupted-maximum-formula`.
- **Theorem: Central-band exclusion for a declared schedule.** `envnew:interrupted-exclusion`, `envnew:interrupted-threshold`, `envnew:integer-threshold`.
- **Corollary: Linearly many restarts inside the original cut.** `envnew:restart-budget`, `envnew:linear-restarts`.
- **Theorem: Asymptotic threshold for a specified sublinear schedule bound.** `envnew:asymptotic`.
- **Theorem: Necessary weighted occupation profile.** `envnew:weighted-occupation`, `envnew:weighted-count`.
- **Corollary: Nested actual occupation intervals.** `envnew:actual-occupation`, `envnew:actual-occupation-count`.
- **Lemma: Universal affine Diophantine separation.** `envnew:affine-separation`, `envnew:affine-bound`.
- **Theorem: All-return variation and necessary sign changes.** `envnew:sign-changes`, `envnew:span-variation`, `envnew:sign-count-exact`, `envnew:sign-count-linear`.
- **Proposition: A formal central-band profile with many scattered slots.** `envnew:scattered-limit`, `envnew:scattered-count`.

## source cover dynamics

[Complete source](../research_report/sections/source_cover_dynamics.tex).

- **Theorem: Pairwise order under a height budget.** `ordnew:order`, `ordnew:budget`, `ordnew:pair-order`.
- **Corollary: Order rigidity of the prescribed guarded prefix.** `ordnew:contract-order`, `ordnew:distinct`.
- **Corollary: Strict actual extrema forced by loss failure.** `ordnew:extrema`, `ordnew:extrema-count`.
- **Proposition: A rank-rigid two-type counterfamily.** `ordnew:two-types`, `ordnew:two-type-turns`.

## source cover geometry

[Complete source](../research_report/sections/source_cover_geometry.tex).

- **Theorem: Exact coverage capacity and occupation bridge.** `covnew:capacity`, `covnew:capacity-occupation`.
- **Proposition: Canonical full-prefix partition.** `covnew:greedy`.
- **Theorem: Exact interrupted-cover score.** `covnew:score`, `covnew:score-recurrence`, `covnew:score-value`, `covnew:source-target`.
- **Proposition: Capacity and block-length obstruction.** `covnew:slack-one`, `covnew:slack-one-capacity`.

## source cover prime escape

[Complete source](../research_report/sections/source_cover_prime_escape.tex).

- **Lemma: Fixed nonzero return defects.** `primenew:unit-count`.
- **Lemma: Bounded zero-defect chains.** `primenew:zero-chain`.
- **Theorem: Effective simultaneous prime escape.** `primenew:escape`, `primenew:escape-count`.
- **Corollary: Growing prime pools.** `primenew:growing-pools`, `primenew:liminf`.
- **Lemma: Many short nonzero returns.** `primenew:short-count`, `primenew:short-density`.
- **Theorem: Effective shallow prime-support growth.** `primenew:support-growth`, `primenew:parameter-support`.

## source occupation arithmetic

[Complete source](../research_report/sections/source_occupation_arithmetic.tex).

- **Theorem: An unconditional recursion for the actual odd clock.** `earlynew:time-recursion`, `earlynew:recursion`.
- **Theorem: A growing source-sensitive shallow-free prefix.** `earlynew:window`, `earlynew:shallow-free`.
- **Corollary: A certificate using only the bits of the parameter.** `earlynew:integer-window`, `earlynew:integer-window-formula`.
- **Corollary: The immediate slack-one profile is not actual.** `earlynew:immediate-exclusion`.

## source occupation ramps

[Complete source](../research_report/sections/source_occupation_ramps.tex).

- **Lemma: Bounded ramp to slack one.** `rampnew:ramp`, `rampnew:profile`.
- **Proposition: A delayed tail remains in the real band.** `rampnew:band`, `rampnew:band-window`.
- **Proposition: The delayed tail contributes no profitable cap.** `rampnew:score`, `rampnew:erase`.
- **Theorem: A formal obstruction after any short guarded prefix.** `rampnew:uniform`.
- **Corollary: Every pointwise constant-run bound still holds.** `rampnew:all-runs`.

## source occupation carry

[Complete source](../research_report/sections/source_occupation_carry.tex).

- **Proposition: Exact cofactor and normalized-carry identities.** `carrynew:identity`, `carrynew:cofactor`, `carrynew:oddness`, `carrynew:telescoping`.
- **Theorem: Necessary carry growth and a conditional exclusion.** `carrynew:growth`, `carrynew:growth-bound`.
- **Lemma: Compact entry and linear normalized-carry growth.** `carrynew:compact-entry`, `carrynew:linear-tail`.
- **Theorem: A limitation of sublinear carry potentials.** `carrynew:potential-obstruction`.
- **Proposition: Inverse parameter precision at shallow visits.** `carrynew:precision`.
- **Proposition: Injective long windows.** `carrynew:long-windows`.

## source occupation rank

[Complete source](../research_report/sections/source_occupation_rank.tex).

- **Theorem: Intrinsic rank must grow.** `ranknew:intrinsic`, `ranknew:rank-bound`.
- **Theorem: Finite coset-coverage bound.** `ranknew:coset-escape`, `ranknew:finite-escape`.
- **Corollary: A fraction of the selected visits must escape.** `ranknew:selected-fraction`, `ranknew:growth-budget`, `ranknew:escape-fraction`.
- **Corollary: Effective finite coverage contradiction.** `ranknew:finite-contradiction`, `ranknew:effective-threshold`.
- **Proposition: Zero chains when the all-one ratio is excluded.** `ranknew:zero-cosets`.

## source upper dynamics

[Complete source](../research_report/sections/source_upper_dynamics.tex).

- **Lemma: A terminal budget and its backward refinement.** `earlyupper:budget`, `earlyupper:budget-formula`.
- **Theorem: Whole-window carry upper bound.** `earlyupper:carry`, `earlyupper:carry-upper`, `earlyupper:exponential`.
- **Corollary: Reciprocal moments and slack.** `earlyupper:moments`, `earlyupper:moment-formula`, `earlyupper:slack`.
- **Proposition: An integer window certificate.** `earlyupper:integer`, `earlyupper:integer-formula`.
- **Corollary: Upper bounds for the actual nonlinear correction.** `earlyupper:actual-correction`, `earlyupper:reciprocal-state`, `earlyupper:log-correction`.

## source upper precision

[Complete source](../research_report/sections/source_upper_precision.tex).

- **Theorem: A cumulative valuation budget bounds carry.** `precisionnew:budget`, `precisionnew:budget-bound`.
- **Theorem: Actual stopped carry.** `precisionnew:stopped`, `precisionnew:stopped-bound`, `precisionnew:source-stopped`.
- **Proposition: Exact precision decoder.** `precisionnew:decoder`.

## source upper transfer

[Complete source](../research_report/sections/source_upper_transfer.tex).

- **Proposition: Upper bound using the full central endpoint.** `uppernew:band-upper`, `uppernew:band-exact`, `uppernew:band-rational`.

## source upper arithmetic

[Complete source](../research_report/sections/source_upper_arithmetic.tex).

- **Theorem: Adjacent-cofactor counting.** `cofnew:edge-count`, `cofnew:M`.
- **Theorem: Layerwise carry upper certificate.** `cofnew:upper`, `cofnew:layer`.
- **Corollary: An explicit certificate for \(m/60\).** `cofnew:sixty`, `cofnew:h3`, `cofnew:finite`.
- **Corollary: A positive fraction of covered pairs.** `cofnew:fraction`, `cofnew:fraction-bound`.

## post stopping arithmetic

[Complete source](../research_report/sections/post_stopping_arithmetic.tex).

- **Theorem: Constant-slack residence.** `resnew:residence`, `resnew:residence-exact`, `resnew:residence-explicit`.
- **Corollary: Carry during constant residence.** `resnew:carry`, `resnew:carry-bound`, `resnew:post-stop-carry`.
- **Theorem: A shared dictionary across disjoint visits.** `resnew:shared`, `resnew:shared-count`, `resnew:shared-carry`.
- **Corollary: Actual exclusion of the complete ramp tail.** `resnew:ramp`.

## post stopping renewal

[Complete source](../research_report/sections/post_stopping_renewal.tex).

- **Lemma: Automatic interior guards and exact next entry.** `renewalnew:entry`, `renewalnew:entry-formula`.
- **Theorem: Sharp block budget.** `renewalnew:block`, `renewalnew:Q`, `renewalnew:phi`, `renewalnew:block-upper`.
- **Theorem: Whole-cut and post-stop renewal ledgers.** `renewalnew:ledger`, `renewalnew:whole-ledger`, `renewalnew:later-ledger`, `renewalnew:source-ledger`.
- **Theorem: A certificate using only short renewals.** `renewalnew:short`, `renewalnew:short-upper`, `renewalnew:short-threshold`.
- **Proposition: Post-stop numerical redundancy.** `renewalnew:yu`.

## post stopping precision

[Complete source](../research_report/sections/post_stopping_precision.tex).

- **Lemma: Sharp carry cost of a precision refinement.** `postprecision:refinement`, `postprecision:refinement-cost`.
- **Theorem: The same exponential bound at enlarged precision.** `postprecision:enlargement`, `postprecision:enlarged-bound`.

## renewal depth budget

[Complete source](../research_report/sections/renewal_depth_budget.tex).

- **Lemma: Terminal phase price.** `depthnew:terminal-price`, `depthnew:phase-price`.
- **Theorem: Weighted terminal-depth ledger.** `depthnew:ledger`, `depthnew:weighted-ledger`.
- **Corollary: A sufficient weighted $m/60$ certificate.** `depthnew:m60`.
- **Corollary: The more permissive $m/29$ count.** `depthnew:m29`.
- **Corollary: A sufficient direct weighted budget.** `depthnew:weighted-direct`.

## changing slack renewal

[Complete source](../research_report/sections/changing_slack_renewal.tex).

- **Theorem: Arbitrary-intercept mechanical residence.** `switchtail:mechanical`.
- **Lemma: Hit and joins.** `switchtail:join`.
- **Theorem: Both original real band edges.** `switchtail:band`.
- **Proposition: The earlier cap score and level tests.** `switchtail:score`.
- **Proposition: Linear expensive renewals.** `switchtail:renewals`.
- **Corollary: Actual exclusion of the full changing-slack tail.** `switchtail:exclusion`.
- **Proposition: Disjoint downward variation.** `switchtail:deep-count`.

## changing slack arithmetic

[Complete source](../research_report/sections/changing_slack_arithmetic.tex).

- **Theorem: Exact Mersenne prehistory.** `switcharith:prehistory`.
- **Lemma: Terminal levels and one combined strip.** `switcharith:terminal`.
- **Theorem: One injective past dictionary for all expensive terminals.** `switcharith:injection`.
- **Corollary: Weighted dictionary form of the source target.** `switcharith:weighted`.
- **Theorem: Exact two-sided word class.** `switcharith:crt`.
- **Corollary: Capacity of a specified interval cover.** `switcharith:capacity`.
- **Proposition: Refinement of one fixed complete prefix.** `switcharith:nested`.

## proof completion contract

[Complete source](../research_report/sections/proof_completion_contract.tex).

- **Theorem: Relative certificate closure.** `completionnew:closure`.
- **Proposition: A deep formal continuation with tiny carry.** `completionnew:deep-control`, `completionnew:carry`.

## bounded entry arithmetic

[Complete source](../research_report/sections/bounded_entry_arithmetic.tex).

- **Lemma: Total downward variation.** `boundedcarry:variation`.
- **Theorem: A fixed-weight bound for deep entries.** `boundedcarry:fixedweights`.
- **Corollary: A growing cutoff.** `boundedcarry:growing`.
- **Lemma: Deep carry excess per unit of slack drop.** `boundedcarry:rho`.
- **Theorem: Hybrid carry ledger.** `boundedcarry:ledger`.
- **Corollary: A sufficient source target at depth seven.** `boundedcarry:target`.
- **Proposition: Internal words and the following guard.** `boundedcarry:vocabulary`.
- **Proposition: Precision at a bounded anchor.** `boundedcarry:precision`.

## bounded entry dynamics

[Complete source](../research_report/sections/bounded_entry_dynamics.tex).

- **Lemma: Bounded entries after a short block.** `boundedgrammar:entry`.
- **Theorem: The exact free-phase vocabulary.** `boundedgrammar:vocabulary`.
- **Proposition: Short windows cannot give the full-strip target.** `boundedgrammar:capacity`.

## bounded entry formal

[Complete source](../research_report/sections/bounded_entry_formal.tex).

- **Lemma: Two deterministic mark sites per block.** `boundedformal:sites`.
- **Theorem: Full real-band family with expensive short renewals.** `boundedformal:fallback`.
- **Lemma: Late entry and eleven possible offsets.** `boundedformal:late`.
- **Lemma: A collision determines distinct bits in descending order.** `boundedformal:triangular`.
- **Theorem: An exponential subfamily with injective long past words.** `boundedformal:injection`.

## first block credit

[Complete source](../research_report/sections/first_block_credit.tex).

- **Lemma: The first complete block and its remaining variation.** `firstcredit:variation`.
- **Lemma: Endpoint domination.** `firstcredit:endpoint`.
- **Theorem: The first-block credit ledger.** `firstcredit:ledger`.
- **Lemma: Rational horizon envelopes.** `firstcredit:envelopes`.
- **Corollary: A conditional source target at weight 1500.** `firstcredit:target`.

## source curvature

[Complete source](../research_report/sections/source_curvature.tex).

- **Lemma: Finite binomial remainder.** `sourcecurvature:binomial`.
- **Theorem: Exact source curvature.** `sourcecurvature:exact`.
- **Theorem: A common low-bit slope.** `sourcecurvature:slope`.
- **Corollary: Explicit short-word inverse.** `sourcecurvature:wordinverse`.
- **Proposition: Exact lifts with doubling precision.** `sourcecurvature:algorithm`.

## source ramp exclusion

[Complete source](../research_report/sections/source_ramp_exclusion.tex).

- **Lemma: Exact valuation-three certificate.** `sourcebit:three-certificate`, `sourcebit:three-source-congruence`.
- **Theorem: Uniform exclusion of the marked family's common ramp.** `sourcebit:ramp-exclusion`.
- **Corollary: A high inverse bit before all later marks.** `sourcebit:ramp-high-bit`.

## cutoff envelope

[Complete source](../research_report/sections/cutoff_envelope.tex).

- **Lemma: Two possible maximizing lengths.** `cutoff:maximum`.
- **Theorem: General-cutoff first-block ledger.** `cutoff:ledger`.
- **Lemma: Short endpoint and phase compensation.** `cutoff:phase`.
- **Corollary: A sufficient depth-nine source condition.** `cutoff:nine-target`.

## cutoff source task

[Complete source](../research_report/sections/cutoff_source_task.tex).

- **Lemma: Completed weight forces incoming carry.** `cutoffsource:carrylower`.
- **Theorem: Height of the direct late-word target.** `cutoffsource:heighttheorem`.

## cofactor potential

[Complete source](../research_report/sections/cofactor_potential.tex).

- **Proposition: Exact first-departure precision.** `shiftpotential:precision`.
- **Proposition: Bounded residence of a neutral run.** `shiftpotential:neutralrun`.
- **Theorem: Normalized ratio precision and height.** `shiftpotential:height`.

## cofactor elimination

[Complete source](../research_report/sections/cofactor_elimination.tex).

- **Proposition: Scope of exact linear cancellation.** `sourceelimination:linear`.
- **Theorem: The exact lattice of surviving combinations.** `sourceelimination:lattice`.

## cofactor certificate

[Complete source](../research_report/sections/cofactor_certificate.tex).

- **Proposition: Nonzero small-combination bound.** `sourcecombination:nonzero`.
- **Theorem: A sufficient actual-source rejection certificate.** `sourcecombination:certificate`.

## precision lattice

[Complete source](../research_report/sections/precision_lattice.tex).

- **Theorem: Exact precision-constrained lattice.** `precisionlattice:exact`.

## precision geometry

[Complete source](../research_report/sections/precision_geometry.tex).

- **Proposition: An elementary short vector and its parity.** `precisiongeometry:pigeonhole`.
- **Theorem: Sharp universal bound with an odd source coefficient.** `precisiongeometry:oddnorm`.
- **Lemma: The source cut excludes zero in the pigeonhole box.** `precisiongeometry:nonzero`.

## precision selection

[Complete source](../research_report/sections/precision_selection.tex).

- **Lemma: Eligible anchors in a weight violation.** `precisionselection:eligible`.
- **Proposition: Direct pair certificate.** `precisionselection:directpair`.

## endpoint exposure

[Complete source](../research_report/sections/endpoint_exposure.tex).

- **Theorem: Full-exposure conditional carry budget.** `fullexposure:budget`.
- **Corollary: Distinct cutoff-nine full-exposure alternative.** `fullexposure:cutoff`.

## endpoint band

[Complete source](../research_report/sections/endpoint_band.tex).

- **Proposition: Required carry in the central band.** `endpointband:carry`.
- **Theorem: Reduced height of an alternative-candidate ratio.** `endpointband:height`.

## endpoint selection

[Complete source](../research_report/sections/endpoint_selection.tex).

- **Lemma: Many eligible terminal anchors.** `endpointselection:count`.
- **Lemma: Nonzero generic vector at a late anchor.** `endpointselection:nonzero`.

## background dyadic

[Complete source](../research_report/sections/background_dyadic.tex).

- **Lemma: The reduced denominator under one step.** `bgdyadic:denominators`.
- **Proposition: Finite parity cylinders.** `bgdyadic:cylinders`, `bgdyadic:cylinder-residue`.
- **Theorem: Parity conjugacy and exact distance.** `bgdyadic:conjugacy`, `bgdyadic:conjugacy-equations`.
- **Proposition: Rationality of a binary expansion.** `bgdyadic:binary-rationality`.
- **Proposition: What rationality of the code means.** `bgdyadic:orbit-rationality`, `bgdyadic:rational-image`.

## guarded descent

[Complete source](../research_report/sections/guarded_descent.tex).

- **Definition: Reduction certificate and coverage.** `red:certificate`.
- **Proposition: Strong-induction closure.** `red:induction`, `smaller:coalescence`, `limits:interval`.
- **Proposition: Minimality distinguishes the two exclusions.** `limits:minimum`.
- **Lemma: Unique parity cylinder.** `cert:parity`, `cert:affine`.
- **Definition: Inverse word map.** `cert:inverse-map`, `constraint:coordinates`.
- **Lemma: Inverse admissibility.** `cert:inverse`.
- **Theorem: Soundness and pointwise completeness.** `cert:sound-complete`.

## background termination

[Complete source](../research_report/sections/background_termination.tex).

- **Proposition: Natural ranks and terminating recursion.** `bgtermination:natural`.

## rational coverage

[Complete source](../research_report/sections/rational_coverage.tex).

- **Theorem: Totality and soundness of the rational generator.** `rat:total`, `rat:intertwining`.
- **Theorem: Exact image of the positive integer terminating basin.** `rat:coverage`, `rat:image`.
- **Theorem: Exact index depth.** `rat:exact-depth`, `rat:level`.
- **Theorem: A necessary cost of exhaustive index coverage.** `rat:sparse-indices`, `rat:index-sparsity`.
- **Theorem: Natural rank for denominator clearing.** `rat:denominator-clear`, `rat:clearing-steps`.
- **Proposition: Exact denominator-three criterion.** `rat:denominator-three`, `rat:classical-generator`.

## tree approximation

[Complete source](../research_report/sections/tree_approximation.tex).

- **Proposition: Approximation and the exact stabilization obligation.** `treeapprox:stabilization`.
- **Proposition: Only three terminal anchors.** `treeapprox:anchors`, `treeapprox:anchor-index`, `treeapprox:anchor-source`, `treeapprox:denominator-precision`.
- **Corollary: What an integral tree approximant certifies.** `treeapprox:finite-hit`.

## selectors

[Complete source](../research_report/sections/selectors.tex).

- **Definition: Frozen base selector.** `hier:base`.
- **Theorem: Independent totality and soundness.** `hier:totality`.
- **Theorem: Completeness relative to a finite descent witness.** `hier:relative`, `hier:union`.
- **Theorem: Separation for the frozen hierarchy.** `hier:strict`.

## actual phases

[Complete source](../research_report/sections/actual_phases.tex).

- **Lemma: Closed-phase arithmetic bound.** `phase:conditional`.
- **Proposition: Actual phase bound.** `phase:square`, `phase:square-bound`.
- **Theorem: Least-crossing phase clipping.** `phase:clipping`, `phase:least`, `phase:clip-bound`, `phase:success`.
- **Proposition: Finite rank for phase calls.** `phase:call-rank`.
- **Theorem: Finite-budget maximal-phase completeness.** `phase:budget-complete`.

## structured families

[Complete source](../research_report/sections/structured_families.tex).

- **Lemma: Exact shadow length.** `structured:shadow`, `structured:shadow-identity`.
- **Theorem: Uniform descent transfer.** `structured:descent-transfer`, `structured:center-cutoff`.
- **Corollary: A dichotomy for families approaching a center.** `structured:dichotomy`.
- **Proposition: Deciding contraction from a supplied cycle.** `structured:eventual-cycle`.
- **Theorem: Certified patterned families.** `structured:pattern-exclusions`, `structured:motif-family`.
- **Proposition: Complete-tail classification in the residual families.** `structured:complete-tails`.
- **Proposition: An infinite $1100$ obstruction.** `structured:reset-obstruction`, `structured:reset-further-endpoint`.

## smaller obligations

[Complete source](../research_report/sections/smaller_obligations.tex).

- **Definition: One-odd-run inverse.** unlabelled.
- **Theorem: Exact finite inversion in the one-odd-run template.** `smaller:inverse-decision`, `smaller:inverse`, `smaller:inverse-cutoff`.
- **Theorem: An infinite obstruction to all smaller one-phase ancestors.** `smaller:explicit-obstruction`.
- **Theorem: Necessary window for a smaller one-phase merger.** `smaller:forward-window`, `smaller:forward-constraints`, `smaller:forward-cutoff`.
- **Proposition: Necessary odd depth of a smaller ancestor.** `smaller:ternary-depth`.
- **Theorem: Finite certificates strengthen the ternary-depth bound.** `smaller:certified-depth`, `smaller:depth-test`.

## background approximation

[Complete source](../research_report/sections/background_approximation.tex).

- **Lemma: A nonzero integer cannot be too small and too divisible.** `bgapprox:integer-bound`, `bgapprox:cleared-bound`.
- **Lemma: Two power valuations used in the report.** `bgapprox:unit-powers`.
- **Lemma: Determinant and approximation error.** `bgapprox:cf-determinant`.
- **Lemma: Simple-root lifting and exact distance.** `bgapprox:hensel-lemma`, `bgapprox:hensel-distance`.
- **Lemma: Height of the inverse polynomial's roots.** `bgapprox:root-height`.

## background reconstruction

[Complete source](../research_report/sections/background_reconstruction.tex).

- **Lemma: Bounded reconstruction height and exact recovery.** `bgapprox:reconstruction-height`.

## arithmetic reductions

[Complete source](../research_report/sections/arithmetic_reductions.tex).

- **Proposition: Exact integer reduction test.** `arith:integer-test`, `arith:integer-margin`.
- **Theorem: Uniform smaller-source merger.** `arith:uniform`, `arith:uniform-guard`, `arith:uniform-source`, `arith:uniform-paths`.
- **Theorem: Complete two-phase minimum-source decision.** `arith:two-phase`, `arith:intermediate-bound`.
- **Theorem: Checkpoint ternary-depth bound.** `arith:checkpoint-depth`, `arith:checkpoint-basic-bound`.
- **Theorem: Finite certificates strengthen the checkpoint bound.** `arith:checkpoint-strength`, `arith:strength-test`.
- **Theorem: No early one-odd-run merger after a Mersenne ascent.** `arith:delay`, `arith:delay-test`.
- **Proposition: Collapse at the first completed Mersenne phase.** `arith:first-checkpoint`.

## arithmetic approximation

[Complete source](../research_report/sections/arithmetic_approximation.tex).

- **Definition: Residual anchors and fixed shadows.** unlabelled.
- **Theorem: Anchor depth and uniqueness.** `approx:anchor-depth`.
- **Theorem: Restrictions on variable word descriptions.** `approx:word-families`.
- **Theorem: Deficit and surplus classification.** `approx:two-phase-classification`, `approx:exact-slope`, `approx:surplus`.
- **Definition: Ternary exponent centers.** unlabelled.
- **Theorem: Truncation and uniform exclusions.** `approx:centers`.
- **Theorem: Uniform growth of the first even run.** `approx:yu`, `approx:yu-growth`.
- **Theorem: Fixed boundary bands.** `approx:boundary`, `approx:boundary-congruence`.
- **Theorem: Algebraic degree versus required inverse depth.** `approx:algebraic-bands`, `approx:degree-cone`.
- **Theorem: Short cofactor inverse words.** `approx:cofactor`.
- **Definition: First coefficient crossing and its threshold.** unlabelled.
- **Theorem: Conditional descent with a polynomial exception bound.** `approx:crossing`, `approx:polynomial-threshold`, `approx:crossing-budget`.
- **Proposition: Exact finite-budget envelope.** `approx:envelope`.

## background density

[Complete source](../research_report/sections/background_density.tex).

- **Lemma: An elementary parity-count bound.** `bgdensity:count`.
- **Theorem: Almost every integer has a first descent.** `bgdensity:descent`, `bgdensity:finite`.

## rational constraints

[Complete source](../research_report/sections/rational_constraints.tex).

- **Theorem: Exact distinct-odd product bound.** `constraint:sixth-power`, `constraint:product`, `constraint:integer-bound`.
- **Corollary: Descent or an odd-state repetition.** `constraint:descent-or-repeat`.
- **Theorem: Exact filtered product and a ninth-power bound.** `constraint:ninth-power`, `constraint:filtered-product`, `constraint:ninth-integer-bound`.
- **Theorem: Expansion records forced by distinct integer states.** `constraint:multiplier-record-bound`, `constraint:global-record-bound`, `constraint:target-record-bound`.
- **Theorem: Finite upper-cap alternative and multiplier-band exit.** `constraint:band-exit`, `constraint:band-root-bounds`.
- **Corollary: Bounded cumulative multipliers characterize periodicity.** `constraint:multiplier-periodicity`.

## actual parity

[Complete source](../research_report/sections/actual_parity.tex).

- **Definition: Canonical residual tail.** unlabelled.
- **Theorem: Exact initial word and tail crossing.** `parity:checkpoint`, `parity:crossing`.
- **Theorem: Actual parity parameterization.** `parity:isometry`.
- **Lemma: Robust multiplier criterion.** `parity:robust-multiplier`.
- **Theorem: Linear tail-balance criterion.** `parity:balance`, `parity:balance-target`.
- **Proposition: Uniform repetition restriction.** `parity:repetition`.

## parity gap

[Complete source](../research_report/sections/parity_gap.tex).

- **Definition: Odd excess.** unlabelled.
- **Proposition: Certified finite window.** `gap:finite-excess`, `gap:excess`.
- **Corollary: A sufficient endpoint extension.** `gap:endpoint`, `gap:endpoint-target`.
- **Proposition: Late repetitions and accumulated description.** `gap:description`, `gap:late-bound`, `gap:description-bound`.

## background words

[Complete source](../research_report/sections/background_words.tex).

- **Theorem: One-sided Morse--Hedlund theorem.** `bgwords:morse-hedlund`.
- **Proposition: Counts and complexity of mechanical words.** `bgwords:mechanical`.
- **Lemma: Commuting words.** `bgwords:commutation`.
- **Lemma: Cube-freeness.** `bgwords:cube-free`.
- **Lemma: Exact error and functional lifting.** `bgwords:pade-error`, `bgwords:exact-pade-error`.

## structured word obstruction

[Complete source](../research_report/sections/structured_word_obstruction.tex).

- **Theorem: Pad\'e exclusion of an aperiodic expanding word.** `gap:pade`, `gap:seed`.
- **Corollary: Paired-block family.** `gap:paired-blocks`.
- **Proposition: Finite agreement bound.** `gap:overlap`.

## rational tails

[Complete source](../research_report/sections/rational_tails.tex).

- **Definition: Rational approximation certificate.** `tails:certificate`.
- **Theorem: All binary multiplier parameters.** `tails:universal-product`.
- **Theorem: Binary Thue--Morse rationality classification.** `tails:classification`.
- **Theorem: Four-length disagreement.** `tails:four-length`.
- **Theorem: Uniform replacement deadline.** `tails:replacements`.
- **Corollary: Hamming separation.** `tails:hamming`, `tails:hamming-bound`.
- **Theorem: Valuation-substitution codes.** `tails:ruler`.
- **Theorem: Factor complexity of a rational parity word.** `tails:complexity`, `tails:complexity-bound`.
- **Theorem: Finite low-complexity descent criterion.** `tails:finite-complexity`.

## paper173 descent

[Complete source](../research_report/sections/paper173_descent.tex).

- **Theorem: Finite descent from local complexity, Weaver.** `p173:finite`.
- **Corollary: Superlinear complexity of aperiodic rational orbits.** `p173:superlinear`.
- **Corollary: Finite lower complexity ratio forces irrationality.** `p173:irrationality`.
- **Proposition: Biased finite words with many distinct factors.** `p173:biased-proposition`.

## paper173 application

[Complete source](../research_report/sections/paper173_application.tex).

- **Proposition: Applying FT at the checkpoint.** `p173app:checkpoint`, `p173app:height-sandwich`.
- **Proposition: Applying FT directly to \(N_r\).** `p173app:direct`.

## paper173 effective runs

[Complete source](../research_report/sections/paper173_effective_runs.tex).

- **Lemma: Uniform bound for a constant run after any prefix.** `p173effrun:run`, `p173effrun:run-bound`.
- **Theorem: Effective odd-run count at every horizon.** `p173effrun:count`, `p173effrun:count-bound`, `p173effrun:rate`.
- **Corollary: An explicit deadline for any fixed number of odd runs.** `p173effrun:first-runs`, `p173effrun:first-deadline`.

## paper173 interface

[Complete source](../research_report/sections/paper173_interface.tex).

- **Proposition: A fixed-coordinate obstruction.** `p173int:interface`, `p173int:gap`, `p173int:telescope`.
- **Proposition: An exact-checkpoint countermodel to height-only grouping.** `p173int:countermodel`, `p173int:recurrence`, `p173int:counter-telescope`.
- **Lemma: Height does not imply membership in a sequence field.** `p173int:field`.

## first passage offsets

[Complete source](../research_report/sections/first_passage_offsets.tex).

- **Proposition: Exact renewal and offset identities.** `passage:identities`, `passage:valuation-target`, `passage:offset-identity`, `passage:three-adic-source`.
- **Theorem: Fixed-total primitive Fourier decay.** `passage:fixed-sum`, `passage:fixed-sum-bound`.

## conductor corollary

[Complete source](../research_report/sections/conductor_corollary.tex).

- **Corollary: Uniform decay at every conductor.** `passage:all-conductors`.
- **Corollary: Superpolynomial bounds on individual atoms.** `passage:atoms`.

## paired bridges

[Complete source](../research_report/sections/paired_bridges.tex).

- **Definition: Pair-total bridge.** unlabelled.
- **Theorem: A cyclic bridge occupies at least one rotation.** `passage:bridge`.
- **Theorem: Buffered real affine passage in the final ten steps.** `passage:buffered`.
- **Corollary: Primitive Fourier decay on the bridge subensemble.** `passage:bridge-fourier`.

## conditional obstructions

[Complete source](../research_report/sections/conditional_obstructions.tex).

- **Proposition: A support obstruction to conditional smoothing.** `passage:tv-obstruction`, `passage:tv-support`.
- **Proposition: A nonvanishing primitive coefficient.** `passage:low-mean`, `passage:low-mean-bound`.
- **Proposition: An exact source filter.** `passage:source-filter`, `passage:source-congruence`.

## source cylinders core

[Complete source](../research_report/sections/source_cylinders_core.tex).

- **Theorem: Exact partial-source factorization.** `sourcecyl:factorization`, `sourcecyl:form`, `sourcecyl:mass`.
- **Proposition: Offset translation and rational restart.** `sourcecyl:translation`, `sourcecyl:delta`, `sourcecyl:translated`, `sourcecyl:restart`.
- **Corollary: Uniform decay after a partial source filter.** `sourcecyl:fourier`, `sourcecyl:fourier-bound`.
- **Corollary: A uniform linear amount of source information.** `sourcecyl:linear`.
- **Proposition: An explicit high-conductor obstruction.** `sourcecyl:barrier`, `sourcecyl:barrier-bound`.
- **Example: Failure at the full conductor with both means two.** `sourcecyl:finite-counterexample`, `sourcecyl:finite-bound`.

## source logarithmic precision

[Complete source](../research_report/sections/source_logarithmic_precision.tex).

- **Theorem: Every conductor after logarithmic source precision.** `sourcecyl:logarithmic`, `sourcecyl:logarithmic-bound`.

## source equidistribution

[Complete source](../research_report/sections/source_equidistribution.tex).

- **Theorem: Real-size equidistribution of exact sources.** `sourcecyl:source-equidistribution`, `realsource:discrepancy`.
- **Corollary: Exact wrapped source law after a partial filter.** `sourcecyl:wrapped-source`, `realsource:wrapped-identity`, `realsource:unwrapped-upper`.
- **Corollary: Unwrapped sources after logarithmic source precision.** `sourcecyl:unwrapped-source`, `realsource:conditional-discrepancy`.

## exact source descent

[Complete source](../research_report/sections/exact_source_descent.tex).

- **Corollary: Descent of almost all exact source representatives.** `sourcecyl:ensemble-descent`, `sourcecyl:descent-exponential`, `sourcecyl:descent-conditioned`.

## height selection and debt

[Complete source](../research_report/sections/height_selection_and_debt.tex).

- **Proposition: Height is a complete source selector.** `height:selection`, `height:exact-mass`.
- **Corollary: An unavoidable discrepancy at the selected height.** `height:granularity`.
- **Example: The boundary persists at adjusted mean two.** `height:mean-two`.
- **Theorem: No descent bounds the remaining height debt.** `height:debt`, `height:endpoint-bound`, `height:debt-bound`.
- **Example: Actual residual contraction with unpaid target debt.** `height:residual-example`.

## residual carry pruning

[Complete source](../research_report/sections/residual_carry_pruning.tex).

- **Lemma: No offset exception within the linear budget.** `carryprune:budget`.
- **Proposition: Exact guarded-source equivalence.** `carryprune:barrier`, `carryprune:barrier-condition`.
- **Proposition: Sharp formal bound at a fixed total.** `carryprune:formal-maximum`.
- **Lemma: Twelve-step rotation bound.** `carryprune:twelve`, `carryprune:twelve-value`.
- **Theorem: Improved guarded offset cap.** `carryprune:cap`, `carryprune:cap-formula`.

## carry lifting

[Complete source](../research_report/sections/carry_lifting.tex).

- **Proposition: Terminal suffix and carry digits.** `carrylift:suffix`, `carrylift:carryresidue`.
- **Proposition: Exact backward lift of a fixed suffix.** `carrylift:backward`.
- **Proposition: Exact grid and finite lifting.** `carrylift:crt`, `carrylift:grid`, `carrylift:spacing`.

## residual bridge problem

[Complete source](../research_report/sections/residual_bridge_problem.tex).

- **Proposition: Exact extrema after a source cylinder.** `residualexact:censoredextrema`, `residualexact:feasible`, `residualexact:hull`.
- **Theorem: An interval obstruction with thirteen steps left.** `residualexact:thirteen`.
- **Corollary: An arbitrary censored cylinder.** `residualexact:fourteen`.
- **Theorem: Bounded suffix frontier.** `bridgefront:bulk`, `bridgefront:bulk-band`.
- **Corollary: Only order \(k\) additional exclusions.** `bridgefront:count`.

## separated block certificates

[Complete source](../research_report/sections/separated_block_certificates.tex).

- **Proposition: Exact loss from exposing the actual prefix.** `blockcert:loss`, `blockcert:loss-sum`, `blockcert:headroom`.

## orbit code separation

[Complete source](../research_report/sections/orbit_code_separation.tex).

- **Theorem: Uniform sparsity of one orbit set.** `orbit:sparsity`, `orbit:interval-bound`.
- **Corollary: Uniform reciprocal tails.** `orbit:reciprocal`, `orbit:reciprocal-bound`.
- **Lemma: Integer roots give exact inverse paths.** `orbit:integer-path`, `orbit:inverse-path`.
- **Theorem: Uniform integer-code gap away from a cycle.** `orbit:integer-gap`, `orbit:integer-gap-bound`.
- **Theorem: Exact positive odd integer diagonal.** `orbit:integer-diagonal`.
- **Example: Forward order does not give the root.** `orbit:five`.

## forward two completions

[Complete source](../research_report/sections/forward_two_completions.tex).

- **Proposition: Real convergence and an exact dyadic error.** `forward:real-limit`, `forward:finite-identity`, `forward:future-minimum`.
- **Proposition: An exact reformulation of a nonrepeating orbit.** `forward:converse`, `forward:series`.
- **Proposition: Positivity prevents the direct small-product test.** `forward:approximation-barrier`, `forward:error-product`.

## chronological approximants

[Complete source](../research_report/sections/chronological_approximants.tex).

- **Proposition: All fixed form pairs on the raw sums.** `chrono:all-fixed-forms`, `chrono:fixed-product`.
- **Proposition: Reduced height and exact precision.** `chrono:center-height`, `chrono:reduction`, `chrono:reduced-height`.
- **Proposition: A conditional algebraic-target restriction.** `chrono:algebraic-target`, `chrono:subspace-condition`.

## shifted state units

[Complete source](../research_report/sections/shifted_state_units.tex).

- **Theorem: Evertse--Schlickewei--Schmidt, used as an external input.** `sunits:external`.
- **Definition: Exit and plateau.** `sunits:exit-definition`.
- **Theorem: Finitely many exits with two restricted shifted states.** `sunits:exit`, `sunits:exit-count`.
- **Corollary: Adjacent plateau cofactors cannot use a fixed prime set.** `sunits:escape`.

## positive center units

[Complete source](../research_report/sections/positive_center_units.tex).

- **Corollary: Escape for every fixed positive center above one.** `chrono:positive-center-units`, `chrono:center-unit-count`, `chrono:center-prime-escape`.

## trajectory bridges

[Complete source](../research_report/sections/trajectory_bridges.tex).

- **Proposition: Slack is the original-target height band.** `trajectory:height-band`, `trajectory:band`.
- **Lemma: A failed source bit persists.** `trajectory:frozen-bit`, `trajectory:frozen`.
- **Proposition: One primitive word at a fixed periodic center.** `trajectory:primitive-center`.

## finite phase units

[Complete source](../research_report/sections/finite_phase_units.tex).

- **Theorem: Finitely many nonzero smooth transitions.** `phaseunits:finite`, `phaseunits:exception-count`.
- **Proposition: Dyadic budget along a phase path.** `phaseunits:zero-budget`.
- **Corollary: Simultaneous escape from a finite dictionary.** `phaseunits:escape`.
- **Proposition: Source height and changes of approximant.** `phaseunits:height-budget`, `phaseunits:real-budget`, `phaseunits:integer-budget`.
- **Corollary: Finite covered prefixes and an escape count.** `phaseunits:finite-prefix`, `phaseunits:escape-count`.

## approximation height round

[Complete source](../research_report/sections/approximation_height_round.tex).

- **Proposition: The primitive determinant and cancellation budget.** `heightdiag:determinant`, `heightdiag:cross-determinant`, `heightdiag:cancellation-budget`.
- **Proposition: A reset with fixed completed rationals.** `heightdiag:reset-family`, `heightdiag:two-parameter-source`, `heightdiag:reset-cost`.

## interior cell arithmetic

[Complete source](../research_report/sections/interior_cell_arithmetic.tex).

- **Theorem: Switches in the prescribed carry cell.** `cellround:saturation`, `cellround:budget`, `cellround:radius`.

## classical connections

[Complete source](../research_report/sections/classical_connections.tex).

- **Proposition: A periodic completion retains the source condition.** `classical:source-cylinder`, `classical:periodic-source`, `classical:distance`.
- **Proposition: The permitted exception is the residual source.** `classical:least-source`.

## complex extensions

[Complete source](../research_report/sections/complex_extensions.tex).

- **Proposition: Arbitrarily large nonreal inputs converging to zero.** `holo:nonreal-zero`.

## critical reassessment

[Complete source](../research_report/sections/critical_reassessment.tex).

- **Proposition: Fixed-base three-bit decoder.** `reassess:three-bit`, `reassess:decoder-recurrence`.

## december strategy

[Complete source](../research_report/sections/december_strategy.tex).

- **Theorem: S5. Restrictions on a least counterexample.** `dec:S5`.
- **Theorem: S6. Terminal integrality.** `dec:S6`.
- **Theorem: S7. A fixed pair of words.** `dec:S7`.
- **Theorem: S15. Families in every ternary neighborhood.** `dec:S15`.
- **Theorem: S16. Collapse to the deepest eligible test.** `dec:S16`.
- **Theorem: S17. Six infinite extensions.** `dec:S17`.
- **Theorem: S18. An expanding block.** `dec:S18`.
- **Theorem: S19. Exit coordinates.** `dec:S19`.
- **Theorem: S20. Time and odd-count budgets.** `dec:S20`.
- **Theorem: S21. Uniform inverse guards.** `dec:S21`.
- **Theorem: S22. The refined-anchor criterion.** `dec:S22`.
- **Theorem: S23. A complete resolver.** `dec:S23`.

## december least

[Complete source](../research_report/sections/december_least.tex).

- **Theorem: R6. A uniform correction product.** `dec:R6`.
- **Theorem: R7. A shortest ternary representation.** `dec:R7`.
- **Proposition: R0. Post-exit coverage on full refinements.** `dec:R0`.

## december early

[Complete source](../research_report/sections/december_early.tex).

- **Theorem: R1. Odd excess at the two anchors.** `dec:R1`.
- **Lemma: Lemma 1. Control independent of length.** `dec:earlycontrol`.

## december late

[Complete source](../research_report/sections/december_late.tex).

- **Lemma: Lemma 2. Few distinct late endpoints.** `dec:latecontrol`.
- **Theorem: R2. Density for every fixed forward word.** `dec:R2`.

## december density

[Complete source](../research_report/sections/december_density.tex).

- **Theorem: R3. All incoming lengths at the exit.** `dec:R3`.

## december delay

[Complete source](../research_report/sections/december_delay.tex).

- **Theorem: F. An arbitrary further odd run.** `dec:F`.

## december align

[Complete source](../research_report/sections/december_align.tex).

- **Theorem: R4. A smaller Mersenne comparison.** `dec:R4`.
- **Lemma: R4a. Three coordinates.** `dec:R4a`.
- **Theorem: R5. The separate construction inside the sufficient set.** `dec:R5`.

## december coalescence

[Complete source](../research_report/sections/december_coalescence.tex).

- **Theorem: A. The tail of the identity time.** `dec:A`.

## december applications

[Complete source](../research_report/sections/december_applications.tex).

- **Theorem: B. Density one with a fixed smaller exponent.** `dec:B`.
- **Theorem: C. Uniformity in the initial ascent length.** `dec:C`.

## december bridge

[Complete source](../research_report/sections/december_bridge.tex).

- **Theorem: G. Tracking the expanding block.** `dec:G`.
- **Theorem: H. Waiting after the exact odd run.** `dec:H`.
- **Theorem: I. An equivalent global problem.** `dec:I`.

## december descent

[Complete source](../research_report/sections/december_descent.tex).

- **Theorem: D. The long-ascent test.** `dec:D`.
- **Lemma: D1. The arithmetic estimate.** `dec:D1`.
- **Theorem: E. A uniform progression theorem.** `dec:E`.

## december individual

[Complete source](../research_report/sections/december_individual.tex).

- **Theorem: J. Repeated factors and the preceding multiplier.** `dec:J`.
- **Proposition: J1. Proximity to rational centers.** `dec:J1`.
- **Theorem: K. The necessity of aligned tail clocks.** `dec:K`.

## december allgaps

[Complete source](../research_report/sections/december_allgaps.tex).

- **Theorem: L. No uniform early choice of gap.** `dec:L`.

## december return

[Complete source](../research_report/sections/december_return.tex).

- **Theorem: A bounded search for the first visit.** `dec:rankbound`.
- **Corollary: Cycle sufficiency in both conventions.** `dec:formalhit`.
- **Theorem: A first-return map preserving exactly the cycles.** `dec:formalreturn`.

## landing index

[Complete source](../research_report/sections/landing_index.tex).

- **Definition: Landing index.** unlabelled.
- **Proposition: Exact sampling and lifting.** unlabelled.
- **Lemma: Access to the section.** unlabelled.

## landing sparse

[Complete source](../research_report/sections/landing_sparse.tex).

- **Theorem: Nested ternary landing tests.** `land:general`.

## landing modify

[Complete source](../research_report/sections/landing_modify.tex).

- **Theorem: Changing only odd inputs.** unlabelled.

## landing ballot

[Complete source](../research_report/sections/landing_ballot.tex).

- **Proposition: A ballot correction for landing indices.** unlabelled.

## landing partners

[Complete source](../research_report/sections/landing_partners.tex).

- **Theorem: Descent in the adaptive set.** unlabelled.

## landing unit

[Complete source](../research_report/sections/landing_unit.tex).

- **Theorem: Sharp bounded comparisons.** unlabelled.
- **Corollary: Initial halvings.** unlabelled.
- **Theorem: The four-halving obstruction.** unlabelled.

## landing energy

[Complete source](../research_report/sections/landing_energy.tex).

- **Theorem: Two-sided history estimate.** unlabelled.

## landing images

[Complete source](../research_report/sections/landing_images.tex).

- **Theorem: Image theorem.** unlabelled.

## landing seed

[Complete source](../research_report/sections/landing_seed.tex).

- **Theorem: First return via a seed.** unlabelled.
- **Example: A first return skipping two adaptive visits.** unlabelled.

## landing past

[Complete source](../research_report/sections/landing_past.tex).

- **Lemma: Reverse histories.** unlabelled.

## landing uniform

[Complete source](../research_report/sections/landing_uniform.tex).

- **Theorem: Recurrent set on arbitrary intervals.** unlabelled.

## landing tao

[Complete source](../research_report/sections/landing_tao.tex).

- **Proposition: Passing fixed targets to indices.** unlabelled.
- **Theorem: Transport on the section.** `land:tv`.
- **Theorem: Time to an almost bounded landing.** `land:clock`.
- **Corollary: Slowly growing moduli.** unlabelled.
- **Corollary: Power descent within the adaptive family.** unlabelled.

## shifted sampling

[Complete source](../research_report/sections/shifted_sampling.tex).

- **Proposition: Local descent in shifted coordinates.** unlabelled.
- **Proposition: A total record clock.** unlabelled.

## prefix verification

[Complete source](../research_report/sections/prefix_verification.tex).

- **Lemma: Lifting two paths with different clocks.** unlabelled.
- **Theorem: A kernel-checked interval.** unlabelled.
- **Proposition: Survivors of the specified tests.** unlabelled.

## sequence patterns

[Complete source](../research_report/sections/sequence_patterns.tex).

- **Lemma: Move one odd input.** `seq:one`.
- **Corollary: Terminating growth words.** unlabelled.
- **Theorem: Joint first passage.** `seq:counts`.
- **Theorem: No fixed window suffices.** `seq:norank`.

## record sequences

[Complete source](../research_report/sections/record_sequences.tex).

- **Theorem: Two successive records.** unlabelled.
- **Theorem: Uniform deficit.** `seq:strip`.
- **Proposition: (no optional title).** unlabelled.
- **Lemma: Two sides of a minimum.** unlabelled.
- **Theorem: Separation from mechanical words.** unlabelled.

## inverse competition

[Complete source](../research_report/sections/inverse_competition.tex).

- **Theorem: Competition at every depth.** unlabelled.
- **Theorem: Sharp prefix restriction.** unlabelled.
- **Proposition: A length comparison on simple arcs.** unlabelled.
- **Lemma: Signed inverse steps.** unlabelled.
- **Theorem: A finite equality test.** unlabelled.
- **Corollary: Linear length for any factor.** unlabelled.
- **Theorem: Exact odd-image rate.** unlabelled.
- **Theorem: Fixed counts and varying costs.** unlabelled.
- **Lemma: Block entropy.** unlabelled.
- **Theorem: Two different record rates.** unlabelled.

## optimal prefixes

[Complete source](../research_report/sections/optimal_prefixes.tex).

- **Lemma: Prefix closure.** unlabelled.
- **Theorem: Finite horizon, checked in Lean.** unlabelled.
- **Lemma: Selecting an exponent.** unlabelled.
- **Theorem: Sparse examples.** unlabelled.
- **Theorem: The signed path before a merger.** unlabelled.
- **Proposition: Cost of a late merger.** unlabelled.
- **Theorem: Two minima at every prefix.** unlabelled.
- **Proposition: Localization at fixed charge.** unlabelled.

## finite tuples

[Complete source](../research_report/sections/finite_tuples.tex).

- **Theorem: Time charged to visits.** unlabelled.
- **Proposition: Typical trajectories before the first small value.** unlabelled.
- **Lemma: Missed decreases.** unlabelled.
- **Theorem: Fixed-degree equivalence.** unlabelled.
- **Theorem: Arbitrary prescribed gaps and ascent lengths.** unlabelled.
- **Proposition: A second test without a cycle hypothesis.** unlabelled.
- **Proposition: The same stopping time in every residue class.** unlabelled.

## families parsers

[Complete source](../research_report/sections/families_parsers.tex).

- **Theorem: Terminal ladders.** `fam:terminal-ladders`.
- **Proposition: A supplied finite burst cap.** `parse:finite-burst-bound`, `parse:general-pure-budget`.
- **Theorem: Exact counts for the phase-delimited subclass.** `fam:multi-exact`, `fam:adaptive-bit-bound`.
- **Proposition: Complete connector budgets.** `parse:connector-budget`.
- **Theorem: Direct-tail classes.** `fam:direct-exact-tier`, `fam:direct-family`.
- **Proposition: Paper-only weighted length lemma.** `residual:paper-multi-connector`, `residual:weighted-budget`.

## density

[Complete source](../research_report/sections/density.tex).

- **Lemma: A uniform prefix cover.** `dens:prefix-cover`, `dens:canonical-sum`.

## inverse density

[Complete source](../research_report/sections/inverse_density.tex).

- **Theorem: Quantified limits of unbounded one-phase coverage.** `smaller:density-obstruction`, `smaller:target-density`, `smaller:exponent-density`.

## call ranks

[Complete source](../research_report/sections/call_ranks.tex).

- **Theorem: Exact arbitrary-reset ranks.** `ord:unbounded`, `ord:unbounded-formula`.
- **Theorem: Exact natural ranks for quadratic resets.** `ord:bounded`, `ord:rank-zero`, `ord:rank-resolver`, `ord:rank-drain`.

## ordinal calibration

[Complete source](../research_report/sections/ordinal_calibration.tex).

- **Proposition: Exact basin rank.** `cal:basin`.
- **Proposition: Unbounded finite copying.** `cal:copying`.
- **Proposition: Fixed copy cap.** `cal:copy-cap`.

## rewriting barriers

[Complete source](../research_report/sections/rewriting_barriers.tex).

- **Theorem: Exact subsystem work.** `rw:exact-work`.
- **Proposition: Semantic quotient.** `rw:semantic-quotient`.
- **Proposition: Restriction and lifting.** `rw:lift`, `rw:ordinal-lift`.
- **Proposition: Exact local countdown.** `bar:countdown`.
- **Theorem: Common fixed point.** `bar:common-center`.
- **Proposition: Every maximal cross-block switch is resonant.** `bar:forced-resonance`.
- **Theorem: Constructive finite-feature collision.** `bar:polynomial-collision`.
- **Corollary: (no optional title).** `bar:no-fixed-valuation-rank`.

## rational rank obstruction

[Complete source](../research_report/sections/rational_rank_obstruction.tex).

- **Theorem: No fixed finite rational formula ranks every step.** `constraint:rational-rank`.

## arithmetic supplement

[Complete source](../research_report/sections/arithmetic_supplement.tex).

- **Theorem: A fixed two-phase template with one long run.** `arith:one-long`, `arith:resonant-depth`.

## paper173 sparse runs

[Complete source](../research_report/sections/paper173_sparse_runs.tex).

- **Lemma: Valuation gain in a short sum of units.** `p173run:unit-sum`, `p173run:valuation`.
- **Lemma: Odd-run compression of the inverse offset.** `p173run:compression`, `p173run:offset`.
- **Theorem: Unbounded odd-run count on every linear horizon.** `p173run:theorem`, `p173run:divergence`.
- **Corollary: Sparse inverse-offset exclusion.** `p173run:sparse-offset`.

## paper173 geometry

[Complete source](../research_report/sections/paper173_geometry.tex).

- **Lemma: Periodic agreement at the actual phase.** `p173geo:phase`.
- **Lemma: One periodic extension for a short excursion.** `p173geo:excursion`.
- **Lemma: Rational anchors and an affine group identity.** `p173geo:anchors`, `p173geo:anchor-formula`, `p173geo:group-identity`.
- **Lemma: Finite duration bound and existence of every fixed group.** `p173geo:duration`, `p173geo:duration-bound`.
- **Proposition: A common denominator, a strict real gap, and a telescope.** `p173geo:bridge`, `p173geo:leading-rate`, `p173geo:other-rates`, `p173geo:telescope`.

## paper173 algebra

[Complete source](../research_report/sections/paper173_algebra.tex).

- **Theorem: Rational \(S\)-integer Subspace Theorem.** `p173alg:subspace`.
- **Lemma: Stabilized supports and eventual nonvanishing.** `p173alg:nonvanishing`.
- **Lemma: No exponential cancellation between distinct supports.** `p173alg:real-rate`, `p173alg:max-support`.
- **Lemma: A basis that stays independent on restrictions.** `p173alg:persistent-basis`.
- **Lemma: A basis adapted to real sizes.** `p173alg:weighted-basis`, `p173alg:coefficient-bound`, `p173alg:monomial-bound`.
- **Lemma: One greatest monomial for every finite cutoff.** `p173alg:greatest-monomial`.

## paper173 subspace

[Complete source](../research_report/sections/paper173_subspace.tex).

- **Lemma: Independent replacement rows.** `p173sub:rows`.

## tao uniform renewal

[Complete source](../research_report/sections/tao_uniform_renewal.tex).

- **Theorem: Uniform fixed-sum primitive Fourier decay.** `tiltrenewal:fixed-sum`, `tiltrenewal:eq-1`.
- **Lemma: Uniform nonnegative damping.** `passage:damping`, `tiltrenewal:eq-6`.

## real offsets moments

[Complete source](../research_report/sections/real_offsets_moments.tex).

- **Lemma: Uniform real fractional moments.** `realoffset:moment`.
- **Lemma: Uniform tails after truncation.** `realoffset:tail`.

## real offsets profile

[Complete source](../research_report/sections/real_offsets_profile.tex).

- **Lemma: A finite-sampling comparison.** `realoffset:prefix`.
- **Theorem: Uniform real-offset approximation.** `realoffset:profile`, `realoffset:profile-rate`.
- **Proposition: The real limiting law has no atoms.** `realoffset:nonatomic`.
- **Proposition: Exact positive-moment criterion.** `realoffset:moment-threshold`.
- **Proposition: A structured resonance profile.** `realoffset:resonance`, `realoffset:character-identity`.
- **Theorem: Residual-source resonance.** `realoffset:residual-resonance`, `realoffset:source-profile`.

## source equidistribution proof

[Complete source](../research_report/sections/source_equidistribution_proof.tex).

- **Lemma: Elementary Fej\'er bound.** `realsource:fejer`.

## source interval windows

[Complete source](../research_report/sections/source_interval_windows.tex).

- **Proposition: Nonconcentration on short modular progressions.** `sourceinterval:progressions`, `sourceinterval:bound`.
- **Corollary: Joint integrality and an endpoint window.** `sourceinterval:endpoints`.

## real exact mean

[Complete source](../research_report/sections/real_exact_mean.tex).

- **Theorem: Exact fixed-total first moment.** `realmean:exact`, `realmean:formula`.
- **Corollary: Critical square-root growth.** `realmean:critical`, `realmean:critical-growth`.
- **Proposition: Means away from two and the transition window.** `realmean:regimes`, `realmean:subcritical-first-moment`, `realmean:finite-mean`, `realmean:critical-window`.
- **Corollary: A smaller explicit deep-conductor obstruction.** `realmean:finite-resonance`.

## real lower tails

[Complete source](../research_report/sections/real_lower_tails.tex).

- **Proposition: Exact dyadic scaling at the origin.** `realtail:scaling`.
- **Proposition: Exact finite lower-tail identity.** `realtail:finite-identity`, `realtail:finite-law`.
- **Lemma: Positive mass below a fixed threshold.** `realtail:fixed-threshold`.
- **Theorem: Lower tails on polynomial scales.** `realtail:polynomial`, `realtail:polynomial-bound`.
- **Proposition: No Haar periodization.** `realtail:nonhaar`.
- **Corollary: A finite harmonic detects every compact parameter pair.** `realtail:compact-harmonics`.

## real support carries

[Complete source](../research_report/sections/real_support_carries.tex).

- **Proposition: Quantitative real support.** `realsupport:limiting`.
- **Proposition: Finite approximate completions.** `realsupport:finite`.
- **Proposition: The exact terminal carry lattice.** `sourcecarry:lattice`, `sourcecarry:exact`.
- **Proposition: Carry window under the actual path guards.** `sourcecarry:guarded-window`.

## deep conductors

[Complete source](../research_report/sections/deep_conductors.tex).

- **Corollary: Logarithmically many additional conductor digits.** `depth:log-extension`.
- **Proposition: A boundary resonance at every length.** `depth:boundary-all-lengths`.
- **Proposition: Exact boundary nondecay on a subsequence.** `depth:boundary-subsequence`.
- **Theorem: Near-budget primitive resonances.** `depth:near-budget`, `depth:near-budget-bound`.
- **Example: Word-length slack without a compact mean bound.** `depth:unbounded-mean`.

## carry lifting appendix

[Complete source](../research_report/sections/carry_lifting_appendix.tex).

- **Proposition: A composition attaining the nonzero spacing.** `carrylift:countermodel`, `carrylift:sharpformula`.

## pade specialization

[Complete source](../research_report/sections/pade_specialization.tex).

- **Example: A Pad\'e replacement with worse dyadic precision.** `chrono:pade-counterexample`, `chrono:pade-errors`.

## residual extrema appendix

[Complete source](../research_report/sections/residual_extrema_appendix.tex).

- **Lemma: Exact twelve-term infimum.** `residualexact:rotationlower`.

## residual parameter appendix

[Complete source](../research_report/sections/residual_parameter_appendix.tex).

- **Proposition: The first missing parameter bit.** `paramcarry:defect`, `paramcarry:defect-identity`.
- **Proposition: Small-step formal completion.** `paramcarry:small-step`, `paramcarry:near-offset`.

## residual slack appendix

[Complete source](../research_report/sections/residual_slack_appendix.tex).

- **Lemma: Slack motion and the offset.** `slack:identity`, `slack:motion`, `slack:offset`.
- **Lemma: Binary reduction of the formal optimization.** `slack:binary`, `slack:binary-loss`.
- **Theorem: Few off-barrier checkpoints are impossible.** `slack:sparse`, `slack:sparse-budget`.
- **Corollary: Two off-barrier checkpoints at the objective.** `slack:two-defects`, `slack:carry-improvement`.
- **Proposition: A large low-offset formal family.** `slack:spike-family`, `slack:small-formal-offset`.
- **Lemma: Fixed-modulus saturation in the formal family.** `slack:saturation`.

## separated block moduli

[Complete source](../research_report/sections/separated_block_moduli.tex).

- **Lemma: Growth under unit translations.** `blockmod:subset-growth`.
- **Proposition: Coprime residues in a narrow formal interval.** `blockmod:saturation`, `blockmod:diameter`.
