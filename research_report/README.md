# Collatz Reduction Certificates and Rational Coverage

An expository report of established results, their mathematical
background, and the precise remaining proof obligations.

**Read the report:** [collatz_ordinal_report.pdf](collatz_ordinal_report.pdf).
The LaTeX entry point is [main.tex](main.tex); chapter sources are in
[sections/](sections/), and published and manuscript sources are recorded
in [references.bib](references.bib).

This continuation includes merged main at
2a4ca74f9cdd9ba2f9597ccfec531d0c6ff0a672, after PR #11.
It is maintained on research/source-height-gap.
The current supporting research snapshot is recorded in main.tex and
[source_manifest.json](source_manifest.json).

## Reading map

The report follows dependencies, with background introduced before its
applications.

| Part | Question | Contents |
|---|---|---|
| Shared foundations | How does a parity word encode a number and a finite path? | Rational parity, two-adic completion and conjugacy, reduction certificates, guarded affine and inverse arithmetic. |
| Constructing smaller-source certificates | Can a finite construction produce an integral source smaller than the original target? | Termination ranks, rational image coverage, selectors and phases, rational-center families, height and approximation background, inverse arithmetic. |
| Controlling actual parity | What forces the specified residual trajectory to descend? | A proof of density-one first descent and its limits, rational target coordinates, the actual checkpoint and parity classifier, balance and cumulative constraints. |
| Structured words and approximation | Which proposed parity patterns are incompatible with a rational input? | Word complexity, mechanical words, substitutions and formal Padé approximation, the expanding paired-block example, finite disagreement and complexity bounds. |
| Literature and proof program | What can be reused, and what is still missing? | The rStation comparison and finite local-complexity audit, fixed-total and source-conditioned Syracuse offsets, integer-source distributions and their limitations, followed by exact actual-family proof objectives. |

The introduction has a notation table and reading routes. The last main
section is the proof program. Appendices retain detailed parser catalogs,
subset density calculations, exact ordinal models, rewriting and ranking
obstructions, computation and formalization evidence, longer arithmetic
proofs, the external approximation audit, a short-unit illustration of
the Subspace Theorem, the full proof reconstruction of paper 173, and
the uniform tilted-renewal argument for conditioned offsets, and the
real limiting offset law with its moment, source-discrepancy, and
integer endpoint-window proofs.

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
The orbit-sparsity and inverse-code literature direction is maintained
separately on research/orbit-code-separation, stacked after this branch.

## rStation literature section

The selected review covers post 6 and papers 1, 15, 16, 19, 84, 173, 170, 32,
recording dates, versions, clock conventions, and audit status. It
credits the elementary rational complexity overlap already proved here.
Paper 173's finite-descent and superlinear-complexity arguments have
now passed ordinary proof reconstruction and component cross-review.
The other stronger automatic/substitution claims retain their separate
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

They inherit the common exposition. The source-conditioned continuation
was merged in PR #11. The current source-height branch has no unmerged
dependency and should be merged before the separate orbit-code branch.
Their component notes preserve the distinction between pointwise source
arithmetic, composition ensembles, and inverse paths. The current component
is [source-height-gap/](../research_directions/source-height-gap/README.md).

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

The current component's three exact drivers are:

    python3 research_directions/source-height-gap/check_height_debt_boundaries.py
    python3 research_directions/source-height-gap/verify_real_mean.py
    python3 research_directions/source-height-gap/verify_small_tail.py

All 458 research-source hashes frozen before this continuation remain unchanged.
The historical 11 formal receipts, 188 artifact hashes, and 464 audited
Lean declarations retain their original scope. No new Lean declaration
or replay of the historical Lean suite is claimed.

## Provenance and review

All repository source links are pinned to the supporting research
snapshot. The source manifest preserves the 458 earlier source hashes and adds
the source-height component, written proofs, and finite audit records.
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
