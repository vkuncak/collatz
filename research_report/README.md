# Collatz Reduction Certificates and Rational Coverage

An expository report of established results, their mathematical
background, and the precise remaining proof obligations.

**Read the report:** [collatz_ordinal_report.pdf](collatz_ordinal_report.pdf).
The LaTeX entry point is [main.tex](main.tex); chapter sources are in
[sections/](sections/), and published and manuscript sources are recorded
in [references.bib](references.bib).

This revision integrates two separate research continuations after merged PR
#20, based on main at `e052e090202fe574bff31b10838dfa46971a454c`.
Merge `research/approximation-height-diagnostics` first, followed by
`research/interior-block-phase-defects`. The latter contains the combined
report and PDF; the frozen source snapshot is recorded in `main.tex` and
[source_manifest.json](source_manifest.json).

## Established results and current next task

The shared exact benchmark is complete: 79 prefix records, six interior
carry cells selected before approximation scores, and ten labelled phase
controls. It retains the normalized source and original target separately,
full terminal oddness, reduced rational heights, certified reconstruction
minima or bounds, and both real and arithmetic carry conditions.

The approximation branch proves the primitive determinant and intrinsic
source-cofactor formulas. Its two-parameter actual reset family has only
two completed rationals of heights 1 and 11, with nonzero determinant 8,
while new precision and outgoing cofactor vary independently at the exact
source-size cost. It refutes bounds based on those completion data alone;
it is not asserted to have the residual source form.

The block branch proves modular saturation inside every prescribed central
carry cell under explicit reservation conditions. The auxiliary modulus may
grow linearly with the remaining length, including on a certified infinite
residual parameter progression. The formal words retain the observed
actual prefix cylinder and candidate suffix, but not the full source bits.
This repairs the previous construction's wrong-cell limitation and leaves
exact source matching as the distinguishing condition.

For the six predeclared cells, twelve exact certificates measure the first
exclusion by the existing sharp interval/feasibility test as a complete
actual odd prefix grows. The cuts range from 162 to 661. Some cells remain
until the actual trajectory first descends. These are finite costs for a
specified test, not a uniform theorem or a minimum over binary cylinders.

The main text ends with the next source-dependent targets: specialize the
intrinsic cofactor equation to the actual residual source, and determine
whether the unverified source bits permit a pattern in the ordered block
family. Any estimate must add an exclusion beyond the existing identities
and must account for the same source, horizon, total, and carry cell.
The small-modulus relaxation is no longer a proposed exclusion route
within the theorem's budget. Universal residual descent and Collatz
coverage remain open.

Supporting components:

- [Shared benchmark](../research_directions/approximation-benchmark/README.md)
- [Approximation changes](../research_directions/approximation-height-diagnostics/README.md)
- [Interior blocks and source precision](../research_directions/interior-block-phase-defects/README.md)

All 254 earlier labeled mathematical statements and all 626 prior frozen
research sources are retained. Production checks and independent ordinary
reviews are recorded alongside the components; the final PDF, reference,
source, preservation and visual-review audit is in `report_validation.json`.
No historical Lean replay or external peer review is claimed.

## Short source-conditioned carry exclusions

For the retained r=4 J71 endpoint at horizon 346 and total 639, only three
more actual valuations after prefix 16 exclude the fixed nine-step suffix.
The sharp upper endpoint is then at least 0.175428320893 below the required
endpoint. With no suffix fixed, prefix 32 excludes the endpoint by more
than 0.280532995893. The preceding prefix 18 and 31 intervals still retain it.
These certificates use 56 and 83 normalized-source bits, respectively.

The exact loss from the sharp upper word is nonnegative and equals the
center-defect loss after the fixed length/total terms cancel. This is a
reformulation of the existing source-conditioned extrema, not a second
independent bound. The short certificates remove one high carry; the
bounded-suffix bulk theorem and uniform residual gap remain unchanged.

A separate appendix proves fixed-modulus saturation in a very narrow
formal interval. That interval is far below J71, and the nearby J0 endpoint
is excluded only in the fixed-suffix class, not by the broader prefix-only
interval. The control is not a saturation theorem inside the required
carry cell. Less promising generic modular claims are kept out of the
main proof directions.

Proofs and exact certificates are in
[separated-block-arithmetic/](../research_directions/separated-block-arithmetic/README.md).
The final driver passed 31,744 overlapping exact assertions after integration;
ordinary independent review and the full scope of the final three J0 checks
are recorded with it. The unit-equation direction below remains separate.

## Finite phase dictionaries and source height

A fixed finite dictionary of reduced centers `u/d>=1` with odd numerator
and denominator can now vary with the actual phase. The shifted-state unit
equation has exactly one degeneracy: `2^a c'=3c-1`. A published theorem
bounds all distinct smooth transitions outside that degeneracy. The zero
edges form a functional anchor graph and consume dyadic precision exactly.

On a nonrepeating positive orbit, infinitely many states escape every
center in the dictionary over every fixed finite prime set. A separate
source-height budget bounds any actual labeled prefix in terms of its
number of nonzero phase defects. Combined with the unit-equation count,
it bounds the length of a wholly smooth distinct-state prefix by a huge
constant times the logarithm of its starting value, and gives a logarithmic
count of simultaneous escape states.

The explicit binary family `((10)^(3k)0111)_2` has fixed initial precision
but an unbounded resonant reset into the earlier `(1,2)` shadow family.
It shows why the source-height dependence is necessary. Neither this
family nor exit from its periodic prefix is claimed to settle termination.
A residual survivor must eventually escape any fixed dictionary/prime
model, but no result forces it to admit such a model.

Proofs, primary-source scope, exact controls, and independent reviews are
in [phase-dictionary-units/](../research_directions/phase-dictionary-units/README.md).
The two new drivers passed 452,124 and 906,020 overlapping exact assertions.
The deep unit theorem and the real logarithmic bound are mathematical
inputs/proofs, not conclusions inferred from finite tests. No historical
Lean replay or new proof-assistant declaration is claimed.

## One trajectory in the different approaches

The new expository section gives an exact dictionary between terminal
carry, slack occupation, correction products, inverse completions, and
chronological approximants. Within the established residual linear budget,
slack is exactly the endpoint's dyadic height band. The original-target
score is a completion at center `-N`, and two Mersenne-related centers have
complementary denominator and precision gains. A correctly scoped natural
product bound limits the target completion at critical carry total.

An exact case study follows the same `r=4` source and the stored J71 formal
near-word. The actual orbit first descends at shortcut time 604 and reaches
one at 1306. The formal word first makes an invalid odd-checkpoint claim
at index 17; from checkpoint 18 its source precision is frozen at 52 bits,
although its final division total is 639 and its real endpoint nearly
matches an admitted carry. A figure displays real height and source
precision on the same checkpoint axis.

The center defect connects periodic anchors, word commutation, changes of
chronological completion, and shifted-state unit equations. The explicit
family `2^(3k+1)-5` has exactly `k` initial valuation blocks `(1,2)` and
then valuation 3. Its phase-dependent smooth shifts explain why a theorem
for a fixed center cannot be transferred without checking that hypothesis.
The family supplies finite survivors, with no termination claim for every
member and no assertion that its first exit descends.

The report ends with a source-dependent block relation as the next
objective. The new identities do not close uniform residual descent or
universal reduction coverage. Proofs, exact receipts, and independent
reviews are in
[trajectory-bridges/](../research_directions/trajectory-bridges/README.md).
The final build and preservation audit are in `report_validation.json`.

## Discrete residual carries

The residual chapter defines the exact missing-middle numerator problem,
proves sharp source-cylinder extrema, and proves that an interval-only test
cannot empty the critical-total carry set with thirteen unknown steps after
an exact prefix or fourteen after a censored cylinder. Its main continuation
theorem constructs a broad family of exact backward suffixes: a depth-k
extremal bridge test excludes only O(k) additional endpoints beyond the
sharp prefix interval and terminal modulo-three filter. Sublinear depth
leaves linearly many candidates when the missing middle grows.

The appendices give the explicit inverse of the existing parameter isometry,
its unchanged precision cost, formal interpolation and seven fixed-objective
near-completions, exact slack occupation, a modest two-defect actual-source
restriction, and carefully scoped formal complexity/modulus controls.
The complete source filter is never inferred from a formal near-match.

The four exact production drivers and independent reviews passed. The bridge
controls record 802,773 assertions; the parameter controls record 23,196;
the extrema driver checks 73,560 source-cylinder classes; the slack driver
includes 3,639 formal words and 72,780 occupation assertions. These are finite
controls, not a uniform descent theorem or a new formal proof-assistant run.
All 529 prior frozen research-source hashes and 225 prior labeled statement
blocks are preserved. Final build, hash, reference and rendered-review
details are in `report_validation.json`.

The synthesis and next proof obligations are in
[residual-carry-reconciliation/](../research_directions/residual-carry-reconciliation/README.md).
The main report ends with the source-dependent middle-attainability objective.

## Chronological approximants and prime factors

The chronological chapter proves a raw-sum barrier for every fixed independent pair
of forms at each of infinity, two and three. It then computes the exact
reduced height, dyadic precision and local product for fixed periodic-tail
approximants. A classical unit-equation theorem gives an unconditional
restriction on the shifted numerators: along a nonrepeating positive
orbit, sufficiently late adjacent plateau cofactors cannot both use one
fixed finite prime set. For every fixed positive rational center above
one, the corresponding conclusion holds at every odd transition.

The background is attributed to Mahler, rStation paper 168, the published
ESS theorem and the Subspace Theorem. A short two-unit argument also
removes the wave-height assumption for the prime-set assertion called
Conjecture 3.2 in Verger-Gaugry's paper, using exactly its defined set.
No Collatz conclusion or priority claim is inferred. The conditional
approximation result explicitly assumes algebraicity of the real limit.

The new appendix audits Padé specialization. Its concrete actual-source
control at 263 loses dyadic precision; generic height and error bounds
identify what additional structure must be proved. The appendix does
not claim that every Padé strategy fails.

Proofs, primary-source roles, ordinary reviews, and two exact drivers are
in [chronological-approximants/](../research_directions/chronological-approximants/README.md).
All 513 prior frozen research-source hashes and every prior labeled
statement are preserved. Build and rendered-review details are recorded
in `report_validation.json`. The final main section states the remaining
source-prefix and quantitative approximation objectives.

## Residual carry pruning and exact source precision

The new main chapter retains the complete source congruence and every
original-target guard. In its stated linear budget, survival is equivalent
to exact integer prefix barriers. Their formal fixed-total maximum bounds
the ordered offset, and an exact twelve-term calculation gives the simpler
cap `F_n < Gamma_n (n/4+5/27)`. Near crossing its leading carry width is a
quarter smaller. Four candidate-window counts shrink from 109, 321, 522,
1770 to 79, 231, 376, 1277; they are not actual survivor counts.

A short suffix determines an already integral carry and its exact backward
predecessor. Formal endpoints require the larger joint precision budget
`h+k log_2(3)>s+log_2(W)`. The new appendix gives a sharp countermodel.
The final main section asks for exclusion of the remaining source-prefix
match at the fixed objective, not an unqualified zero-carry exclusion.

Proofs, independent reviews, and exact drivers are in
[residual-carry-lifting/](../research_directions/residual-carry-lifting/README.md).
The two production drivers passed; their receipts state the finite ranges.
All 499 earlier frozen research-source hashes are preserved. The actual
build, reference, hash, and layout checks are in `report_validation.json`.

## Reading map

The report follows dependencies, with background introduced before its
applications.

| Part | Question | Contents |
|---|---|---|
| Shared foundations | How does a parity word encode a number and a finite path? | Rational parity, two-adic completion and conjugacy, reduction certificates, guarded affine and inverse arithmetic. |
| Constructing smaller-source certificates | Can a finite construction produce an integral source smaller than the original target? | Termination ranks, rational image coverage, selectors and phases, rational-center families, height and approximation background, inverse arithmetic. |
| Controlling actual parity | What forces the specified residual trajectory to descend? | A proof of density-one first descent and its limits, rational target coordinates, the actual checkpoint and parity classifier, balance and cumulative constraints. |
| Structured words and approximation | Which proposed parity patterns are incompatible with a rational input? | Word complexity, mechanical words, substitutions and formal Padé approximation, the expanding paired-block example, finite disagreement and complexity bounds. |
| Literature and proof program | What can be reused, and what is still missing? | The rStation comparison and finite local-complexity audit, fixed-total and source-conditioned Syracuse offsets, integer-source distributions and their limitations, orbit sparsity and real/p-adic coding, exact carry lifting, chronological approximants and shifted-state prime restrictions, followed by the remaining arithmetic objectives. |

The introduction has a notation table and reading routes. The last main
section is the proof program. Appendices retain detailed parser catalogs,
subset density calculations, exact ordinal models, rewriting and ranking
obstructions, computation and formalization evidence, longer arithmetic
proofs, the external approximation audit, a short-unit illustration of
the Subspace Theorem, the full proof reconstruction of paper 173, and
the uniform tilted-renewal argument for conditioned offsets, and the
real limiting offset law with its moment, source-discrepancy, and
integer endpoint-window proofs, the source-height and analytic boundary results,
and a self-contained uniform orbit-sparsity proof.

## Background proved in the exposition

The five background chapters supply:

- Reduced-denominator dynamics for rational Collatz, parity cylinders,
  the Q/Phi isometry, and rational binary expansions versus periodic
  Collatz itineraries.
- Natural ranks, lexicographic resets, and the distinction between a
  terminating constructor and coverage of all inputs.
- Height versus divisibility, power valuations, continued-fraction
  determinants and errors, Hensel lifting and exact root distance,
  algebraic degree/height accounting, and the scope of Rhin and Yu.
- An elementary proof of density-one first descent, with an explicit
  coarse finite count, and the distinction between natural, logarithmic,
  and two-adic measure statements.
- One-sided Morse–Hedlund, mechanical-word balance and complexity,
  commutation, Thue–Morse and its functional product, and formal
  coefficient matching with exact two-adic errors.

Short results have complete proofs. Deep estimates are attributed and
their required hypotheses are retained. Worked examples precede their
more technical uses. These chapters are exposition of classical theory
and exact interfaces; no new general Collatz theorem or priority claim
is made.

Supporting notes, primary-source locations, and finite controls are in
[expository_foundations/](../collatz_ordinal/expository_foundations/).

## Established results and the remaining gap

A reduction certificate connects an original target N to a common
checkpoint also reached from some positive integer m<N. Universal
coverage would prove convergence by strong induction. Exact affine
inversion gives one source formula for direct ancestry, forward descent,
and later-checkpoint mergers, while retaining all integer and path guards.

The rational generator is total and has exactly the terminating positive
integers in its integer image. Selectors terminate independently of
Collatz; a reported gap remains possible. Structured rational centers and
the six-phase construction supply infinite families, while inverse
congruence and height arguments exclude several fixed descriptions.
The six-phase exponent class intersects the designated residual family
only at r=2.

For the residual family L_r=2*3^r+1, N_r=2^L_r-1, an actual canonical
checkpoint is reached after L_r+6 shortcut steps. If its next 4L_r bits
contain at most floor(17L_r/8) odd steps, descent follows by time 5L_r+6.
This holds in the twelve stored exact trajectories, but remains open
uniformly. The all-index excess certificate through 8192 steps has a
bounded horizon, different from the proposed growing endpoint 4L_r.

Explicit rational approximants classify all binary Thue–Morse code
pairs, force departure from the designated expanding pattern by 4L_r,
and give further disagreement deadlines after arbitrary prefixes.
Periodic approximants exclude specified valuation-substitution codes
and all Sturmian words. A finite complexity premise also forces actual
descent. These conclusions do not yet supply the signed count required
by the sufficient odd-count inequality.

Paper 173's finite local-complexity theorem is now reconstructed with
its exact rational and finite-window hypotheses. The report gives the
direct transfer at N_r, the alternative transfer at H_r, and the
all-length superlinear-complexity consequence. A stronger all-prefix
odd-run inequality and a polynomial deadline for each fixed number of
odd runs follow from the existing Yu estimate. These improve the
run-count statement already present in the report; they do not control
relative run lengths.

The merged first-passage component proves primitive Fourier decay for the
random Syracuse offset conditioned on a prescribed total valuation,
uniformly on compact mean intervals above log_2(3). The proof adapts
Tao's nonnegative renewal estimate and supplies an exact marked-renewal
potential. Suffix conditioning extends the estimate to every smaller
conductor and gives superpolynomial atom bounds. A cyclic bridge has
polynomial probability and retains cancellation while placing real
affine descent in the last ten odd-to-odd steps under explicit hypotheses.
The report includes short complete proofs of the bridge and two limits:
full conditional fine-scale smoothing fails at mean 8/5, and a primitive
coefficient stays bounded away from zero for means at most 21/20.

The source-conditioned continuation determines exactly what happens
when only part of the dyadic source information is retained. The
remaining valuations form a smaller uniform composition, with an
explicit offset translation and rational restart. Its adjusted mean
determines the available Fourier depth. Logarithmically many prescribed
source bits preserve every original conductor; a linear number can
still leave a uniform smaller range. An explicit 400-step example shows
that 300 free valuations do not suffice for cancellation at the original
full conductor.

An exact modular/real phase identity gives circular interval
equidistribution of the least positive integer source representatives,
including an unwrapped conditional version for logarithmic source
precision. Uniform fractional moments also yield a quantitative real
limiting law and describe deep resonances specific to the residual
source. The limiting law is finite almost surely and has no atoms,
but its mean is infinite at geometric mean two. The report proves
the needed background facts directly and attributes the surrounding
random affine recursion theory.

A separate elementary counting argument gives an exponential bound on
the fraction of assigned representatives that fail endpoint descent,
including after a sufficiently small linear number of source bits.
It uses injectivity and the affine threshold, so the Fourier theorem
is not needed for that conclusion. The source ensemble and comparison
with each representative's own start remain explicit.

A complete source filter still selects at most one word. The new
source discrepancy has arbitrary fixed inverse-power decay, but
its additive count error remains exponentially large on the relevant
composition ensembles. It therefore does not exclude a specified
exceptional source. The next task is a bad-event estimate or exact
arithmetic incompatibility with enough precision to eliminate that
last word. The 17/32 balance-to-descent implication remains available;
its actual all-index premise is open.

The alternative structured-word target is to obtain a fixed finite
arithmetic description from actual parity guards and a no-descent
assumption, or a quantitatively controlled replacement. The exact-H
countermodel proves that uniform coefficient heights alone cannot
supply this description. A source-dependent signed balance proof
remains a separate sufficient route. The complementary inverse
objective is an infinite residual reduction family outside the
descriptions already excluded. The report gives exact formulations
and explains the dependencies for either route.

## Source height and the remaining target cost

The current continuation proves that ordinary height plus the source's
binary-length cylinder already selects zero or one word. Its exact mass
and a growing mean-two family expose the inherent discrepancy scale.
A censored no-descent product retains the original target N, while an
actual r=2 trajectory shows why descent below an intermediate source can
leave that target unreached. The apparent extra drift from the cutoff
bound reproduces the existing balance margin.

The real first moment now has an exact binomial-tail formula, square-root
growth at mean two, and a Gaussian transition window. Exact finite lower
tails, quantitative real support, and a terminal-carry lattice clarify
the additional arithmetic needed. Near coefficient crossing, actual path
guards leave only O(L) carries. Primitive Fourier decay extends through
m+O(log m), while near-budget resonances delimit possible further
extensions. The fixed positive linear-slack region remains open.

Full proofs and finite-control scopes are in
[source-height-gap/](../research_directions/source-height-gap/README.md).
The separate orbit-code direction below is stacked after this component.

## Orbit sparsity and rational series

The new chapter explains why rational affine products naturally have different
real and p-adic limits. Brofferio's random-affinity theorem supplies context;
the deterministic results have their own proofs. Garcia--Tal's published
uniform orbit sparsity is attributed explicitly, and an elementary proof with
exponent 39/40 and an explicit absolute constant is included. The associated
reciprocal bound applies to distinct orbit states and controls the accumulated
correction product before repetition. For the present O(log N) horizons, the
older finite-horizon correction bound remains smaller.

The chapter reconstructs the positive integer outer-code separation in
paper 19, including the exact equality case on reversed positive cycles and
the nonuniform gaps after delayed cycle exits. Composition order is explicit:
the actual chronological valuations of 5, reused as an outer code, represent
1/4, not 5. A fixed-root inverse law therefore cannot be substituted for the
future of a prescribed source.

A separate chronological series gives an exact global reformulation:
`sum 2^(S_(i-1))/3^i` has a finite real value and a negative odd integer
2-adic value exactly when it reconstructs a nonrepeating positive odd orbit.
The dyadic identity is classical; real convergence follows from orbit
sparsity. The converse, future-minimum error estimate, and reduced denominator
are proved. Positivity forces an error-product lower bound, and the six
specified real/dyadic/ternary linear forms have product at least 1/3. Those
forms on those partial sums cannot satisfy a shrinking small-product
hypothesis, even under an additional algebraicity assumption. Other forms,
approximants, and source arithmetic remain possible.

This equivalence does not exclude divergent orbits or additional cycles.
The last main subsection returns to the concrete original-target carry
exclusion and the arithmetic information needed beyond the two limits.
Notes, primary-source roles, ordinary proof reviews and finite controls are
in [orbit-code-separation/](../research_directions/orbit-code-separation/README.md).

## rStation literature section

The selected review covers post 6 and papers 1, 15, 16, 19, 84, 173, 170, 32,
recording dates, versions, clock conventions, and audit status. It
credits the elementary rational complexity overlap already proved here.
Paper 173's finite-descent and superlinear-complexity arguments have
now passed ordinary proof reconstruction and component cross-review.
Paper 19's support and integer-code components also have self-contained
reconstructions. Its trace, inverse-conditioning and quotient claims remain
separate literature leads. The other stronger automatic/substitution claims retain their separate
literature status; this audit does not automatically validate them.

Paper 16's body contains stale pending-review language, while its
appended reviewer report accepts the new extensions. This discrepancy
is recorded explicitly. Platform review status is separate from our
independent proof audit. The finite complexity audit is complete. Its exact imported statements
were checked in ESS, Bilu, and the original Yu paper where used.
The finite mechanical-word interface remains a separate literature
task. None of the qualitative constants is treated as a computed bound.

## Separate research branches

[RESEARCH_DIRECTIONS.md](../RESEARCH_DIRECTIONS.md) maps the continuation
branches and their concrete entry points:

- research/inverse-certificates
- research/actual-parity-balance
- research/structured-parity-approximation
- research/first-passage-offsets
- research/source-conditioned-offsets
- research/source-height-gap
- research/orbit-code-separation

These are historical direction names; their component notes remain in the
repository after integration. The current merge order is stated at the top
of this README. The current phase-dictionary and residual block-arithmetic
continuations remain separate, while sharing the expository report.
Pointwise source arithmetic, composition ensembles, and inverse paths keep
their different hypotheses and completion criteria.

## Build and verify

From the repository root:

    python3 research_report/check_sources.py
    bash research_report/build.sh

The build prefers Tectonic, otherwise latexmk with a complete TeX
installation. Packages are listed in main.tex. There are no external
fonts, shell-escape steps, or bibliography services. Build intermediates
are kept in the ignored build directory; the PDF is tracked.

The four earlier exposition checkers are retained:

    python3 collatz_ordinal/expository_foundations/dyadic/verify_dyadic.py
    python3 collatz_ordinal/expository_foundations/approximation/verify_examples.py
    python3 collatz_ordinal/expository_foundations/words/verify_words.py
    python3 collatz_ordinal/expository_foundations/counting_and_ranks/verify_counting_ranks.py

They check finite examples and algebraic interfaces, not the general
theorems by sampling. The seven paper 173 component drivers and their
finite scopes are listed in
[the paper 173 component](../research_directions/structured-parity-approximation/paper173/README.md).
The five first-passage checkers are listed in that component's README.
The three exact source-conditioned drivers are:

    python3 research_directions/source-conditioned-offsets/verify_partial_conditioning.py
    python3 research_directions/source-conditioned-offsets/verify_real_profile.py
    python3 research_directions/source-conditioned-offsets/verify_source_equidistribution.py

The source-height component's three exact drivers are:

    python3 research_directions/source-height-gap/check_height_debt_boundaries.py
    python3 research_directions/source-height-gap/verify_real_mean.py
    python3 research_directions/source-height-gap/verify_small_tail.py

The orbit-code component has one exact interface driver:

    python3 research_directions/orbit-code-separation/check_orbit_code_interfaces.py

The current planning revision additionally checks its finite interfaces with:

    python3 research_directions/tree-approximation-plan/verify_interfaces.py

All 618 research-source hashes frozen before this planning branch remain unchanged.
The historical 11 formal receipts, 188 artifact hashes, and 464 audited
Lean declarations retain their original scope. No new Lean declaration
or replay of the historical Lean suite is claimed.

## Provenance and review

All repository source links are pinned to the supporting research
snapshot. The source manifest preserves the 618 baseline source hashes and adds
the plan, elementary interface proofs, literature notes, and finite checks.
[REVIEW.md](REVIEW.md) records this revision's review before the
historical reviews.
[dependency_review.md](dependency_review.md) explains the allocation
and essential dependencies.
[report_validation.json](report_validation.json) records the actual
build, reference preservation, source integrity, and PDF inspection.

The existing formal interface uses Lean 4.36.0 and pinned jech-formal
revision d1e620e5f5ba43c73579f1689542a2fde6886944. Formal replay is
a separate operation described in the evidence appendix and
[formal instructions](../collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md).
