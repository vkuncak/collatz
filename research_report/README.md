# Collatz Reduction Certificates and Rational Coverage

An expository report of established results, their mathematical
background, and the precise remaining proof obligations.

**Read the report:** [collatz_ordinal_report.pdf](collatz_ordinal_report.pdf).
The LaTeX entry point is [main.tex](main.tex); chapter sources are in
[sections/](sections/), and published and manuscript sources are recorded
in [references.bib](references.bib).

This revision starts from merged main at
93b82bca7f1807dd99fbf640a0cddbb70168fb26.
The common exposition is maintained on docs/expository-foundations.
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
| Literature and proof program | What can be reused, and what is still missing? | A dedicated rStation comparison followed by the most promising exact proof objectives. |

The introduction has a notation table and reading routes. The last main
section is the proof program. Appendices retain detailed parser catalogs,
subset density calculations, exact ordinal models, rewriting and ranking
obstructions, computation and formalization evidence, longer arithmetic
proofs, and the external approximation audit.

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

The current recommendation is to seek a height-versus-precision
certificate for every bad actual prefix, or another source-dependent
proof of the required parity balance. The complementary inverse
objective is an infinite residual reduction family outside the
descriptions already excluded. The report gives exact formulations
and explains the dependencies for either route.

## rStation literature section

The selected review covers post 6 and papers 1, 15, 16, 84, 173, 170, 32,
recording dates, versions, clock conventions, and audit status. It
credits the elementary rational complexity overlap already proved here.
The stronger external automatic/substitution and superlinear-complexity
claims are compared as literature, not assumed in our theorems.

Paper 16's body contains stale pending-review language, while its
appended reviewer report accepts the new extensions. This discrepancy
is recorded explicitly. Platform review status is separate from our
independent proof audit. The first literature continuations are the
finite complexity and finite mechanical-word interfaces; published
primary sources must be checked when transferring their deep inputs.

## Separate research branches

[RESEARCH_DIRECTIONS.md](../RESEARCH_DIRECTIONS.md) maps the continuation
branches and their concrete entry points:

- research/inverse-certificates
- research/actual-parity-balance
- research/structured-parity-approximation

They inherit the common exposition and remain independent of each
other. Their direction notes state what is established, what is
conditional, and what next result would make progress. The structural
branch starts with a separately proved finite factor-graph interface;
its deeper external arithmetic theorem remains an audit task.

## Build and verify

From the repository root:

    python3 research_report/check_sources.py
    bash research_report/build.sh

The build prefers Tectonic, otherwise latexmk with a complete TeX
installation. Packages are listed in main.tex. There are no external
fonts, shell-escape steps, or bibliography services. Build intermediates
are kept in the ignored build directory; the PDF is tracked.

The four new exposition checkers are:

    python3 collatz_ordinal/expository_foundations/dyadic/verify_dyadic.py
    python3 collatz_ordinal/expository_foundations/approximation/verify_examples.py
    python3 collatz_ordinal/expository_foundations/words/verify_words.py
    python3 collatz_ordinal/expository_foundations/counting_and_ranks/verify_counting_ranks.py

They check finite examples and algebraic interfaces, not the general
theorems by sampling. All earlier research artifacts remain unchanged.
The historical 11 formal receipts, 188 artifact hashes, and 464 audited
Lean declarations retain their original scope. No new Lean declaration
or replay of the historical Lean suite is claimed.

## Provenance and review

All repository source links are pinned to the supporting research
snapshot. The source manifest preserves the 346 earlier source hashes
and adds the expository foundation files.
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
