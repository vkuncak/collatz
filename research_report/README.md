# Collatz Reduction Certificates and Rational Coverage

The report is organized around established results and their dependencies,
with reduction certificates as the common goal of forward descent,
inverse ancestry, and mergers at later checkpoints.
The current supporting research snapshot is
[5aa9ecca337797b289f2be1b7ca39d30a1261b7a](https://github.com/vkuncak/collatz/commit/5aa9ecca337797b289f2be1b7ca39d30a1261b7a),
dated 7 December 2026.

**Read the report:** [collatz_ordinal_report.pdf](collatz_ordinal_report.pdf).
The main LaTeX source is [main.tex](main.tex), with proofs in [sections/](sections/)
and bibliography in [references.bib](references.bib).

## Main argument

1. The problem, proof status, and dependency structure.
2. Reduction certificates, their coverage and induction principle,
   guarded words, exact forward/inverse affine maps, and one source test.
3. The total rational generator, exact basin coverage, denominator clearing,
   the classical denominator-three criterion, and exact index-search bounds.
4. Independent totality and relative completeness of the frozen selector hierarchy.
5. Actual maximal phases, retained-target clipping, and the natural rank
   needed for their recursive calls, with a complete finite-budget phase verifier.
6. Rational-center transfer, uniformly certified digit families, and the
   infinite maximal-phase obstruction to the old grammar, complete-tail
   classifications, new smaller coalescing obligations, exact inverse-depth limits,
   and a complete restricted search for initial-checkpoint mergers.
7. Rational target coordinates, filtered distinct-state inequalities,
   expansion records, arbitrary-ratio multiplier-band exit, the equivalence
   between bounded cumulative multipliers and eventual periodicity.
8. Arithmetic reduction data, a positive uniform six-phase Mersenne merger,
   a complete two-phase inverse decision, arbitrary-word checkpoint-depth bounds,
   a proportional one-run delay, and exact two-phase template obstructions.
9. Arithmetic depth and effective approximation: complete residual phase
   classification, fixed-word and polynomial-family obstructions, real and
   ternary logarithm estimates, algebraic-root exclusion of K=r, the
   uniform degree restriction, and conditional forward crossing thresholds.
10. Actual parity tails: a common residual checkpoint, exact parameter
    classes for every finite tail word, a sufficient linear-time descent
    criterion, a uniform repetition bound, and exact trajectories through r=12.
11. Cumulative parity constraints: a bounded-prefix odd-excess certificate for
    every index, late-repetition and actual-complexity bounds, an expanding
    fourth-power-free word, and explicit Padé exclusion of a nonperiodic
    paired-block family.
12. Rational approximation of structured tails: a complete binary
    Thue–Morse classification, a finite Padé catalogue reaching the `4L`
    budget, prefix replacements and infinite defects, primitive
    substitution codes, and rational-height factor-complexity theorems.
13. The most promising proof directions: signed odd-count control at the
    growing endpoint, with certificates for arbitrary bad actual prefixes
    and integral inverse constructions as complementary routes.

The appendices preserve the detailed family/parser catalogue, subset
density proofs, intrinsic call ranks, abstract ordinal calibration,
mixed-base rewriting and ranking obstructions, targeted search evidence,
formalization/reproducibility records, longer arithmetic proofs, and an
audited account of approximation theorems and their transfer limits. Their placement reflects their
role in the current proof strategy, not a withdrawal of their results.

## Shared definitions

A **reduction certificate** connects an input N and a strictly smaller
source m to a common checkpoint. Its empty-path special cases include
forward descent and direct ancestry. A certificate family's **coverage**
is the set of inputs for which it supplies such a certificate.

The **inverse word map** is the rational inverse of the exact affine
map of a parity word. Positive integer inversion enforces the word's
parities; a guarded word retains its additional source conditions.
Applying an inverse word at a forward checkpoint gives one source
formula for all the constructions, always compared with the original N.

The **target score** D_N(w) uses those same inverse coefficients and
crosses one precisely when an actual forward word descends below N.
The **integer reduction data** (A,B,D) give the exact source (AN+B)/D.
Their **reduction margin** (D-A)N-B is a polynomial inequality certificate
only after integer admissibility and the remaining guards have been proved.
These definitions keep finite construction, source reduction, and universal
coverage distinct.

## Scientific scope

A checked first descent excludes a least counterexample in its class. It
does not alone establish convergence of every member. The rational
generator is total and its positive integer image is exactly the
terminating basin; universal coverage of the positive integers remains
unproved. The proposed repeated-tail grammar is explicitly limited by an
infinite family requiring a maximal 1100 phase before its next tail.

The new common-checkpoint rules exclude further infinite classes from
containing a least nonterminating input, using a strictly smaller source.
Their full one-phase inverse template is still incomplete. Ternary
congruences force growing odd depth even for unrestricted inverse words;
the strengthened bound uses 656 explicitly stored first-hit paths as
finite proof dependencies. For a Mersenne initial odd run, a proved logarithmic
checkpoint window yields a complete linear-candidate scan for one-phase
mergers; the eight recorded residual scans are explicitly finite results. Multiplier-band exit and increasing expansion
records constrain possible counterexamples but do not force descent.

The arithmetic continuation supplies a six-phase reduction for every
Mersenne exponent L congruent to 19 modulo 3,188,646. Its explicit smaller
source has a positive affine margin. This exponent class intersects the
special residual exponents L_r=2*3^r+1 only at r=2; a reduction for an
infinite subfamily of those residual inputs remains open. The new checkpoint
depth strengthening uses a separate, fully stored set of 1,313 first-hit
paths. The complete two-phase search returns sixteen finite gaps for r=1,...,8
at the original and first full-phase endpoints; it makes no claim that two
phases suffice. The one-run delay and fixed-template obstructions are
proved uniformly, not extrapolated from those searches.

The five further rounds prove that the complete maximal-deficit branch
K=r is impossible for every residual index. The argument applies Yu's
theorem to a quartic Hensel root, with all degree and height hypotheses
checked, and completes the small range with 63 exact modular cases.
Uniformly over the remaining deficits, 3^(7K-6r)<10^21(r+1)^3 is necessary.
Every fixed band K=r-j is excluded for r>=max(14j,128). The source
congruences also force the first even length to exceed every polynomial
bound in r eventually. These exclusions concern two complete inverse
phases at the stated checkpoint, not all Collatz trajectories.

On the forward side, a first actual coefficient crossing gives descent
above a polynomial exceptional threshold derived from Rhin. An exact
continued-fraction envelope supplies much sharper finite-budget bounds.
Occurrence of the crossing remains unproved uniformly. The report now
separates these concrete approximation applications from the earlier
nonresonant six-phase construction and from inapplicable unit-equation
or additive-logarithm transfers.

The actual-parity continuation reaches a common checkpoint after L_r+6
steps with L_r+2 odd steps. On each index-parity branch, its parameter
map is a bijective 2-adic isometry: every finite tail word occurs in one
exact parameter class. The new sufficient target is at most
floor(17L_r/8) odd steps in the next 4L_r actual steps. If established,
it forces first descent by time 5L_r+6. It passes all twelve recorded
inputs, but remains open uniformly. A narrower half-balance target at
3L_r is disproved by six recorded cases. Yu at the prime two also
uniformly bounds repetitions of any expanding word at this checkpoint.
The first descent for r=12 occurs at step 4,044,912 from an input with
1,062,883 binary digits. The complete compressed parity prefixes and
an extraction command are stored with the exact computation receipts.

The cumulative-parity continuation proves an all-index bound
`E_r^+(q)^2 <= 2rq` for `q<=8192`, using all 4,095 smaller indices
and an elementary inequality for the rest. The proposed extension to
`q=4L_r` is still open. It also proves a cumulative description bound
and an unconditional growing run count in the actual residual tails.
The late-run target height is proved to grow with the preceding prefix,
which limits direct summation of the local logarithmic estimates.

Cancelled Padé approximants now classify every nonempty binary
Thue–Morse code pair: its seed is rational exactly when the two code
words commute. A catalogue of 41 explicit polynomial pairs forces the
actual residual checkpoint to depart from the expanding `110/1110`
pattern within `4L_r` bits, for every index. After any prefix of length
`d`, another disagreement occurs by `4(L_r+d)`. This gives uniform
Hamming separation and excludes infinite edits whose consecutive
defect-position ratios have limsup greater than four.

Periodic rational approximants also exclude all injective uniform binary
codings of `v_2(n+1) mod k`, for every `k>=2`. A general rational-height
argument forces factor-complexity slope at least `log(2)/log(3/2)` for
any non-eventually-periodic rational-seed word; every Sturmian seed is
therefore irrational. If an actual residual tail has at most `4L_r`
length-`(4L_r-1)` factors within its first `8L_r` bits, descent follows
by `5L_r+6`. This complexity premise has not been proved uniformly.

The remaining signed gap is explicit. Relative to the designated pattern,
the sufficient odd-count criterion needs net `1→0` corrections of at
least `A_W(4L_r)-floor(17L_r/8)`, a quantity at least `(41L_r-8)/56`.
The new theorem guarantees one unsigned mismatch by that horizon.
It does not supply the required count or direction, and does not classify
arbitrary imbalanced actual tails. The literature audit credits
overlapping work and retains the hypotheses of published approximation
theorems; no priority or transcendence claim is made.

Selected inputs with millions of digits were proved convergent by exact
computation. The complete recorded local interval remains 2 through
100,000; these selected computations do not enlarge a contiguous
verification bound. No literature-priority claim is made.

Ordinary proofs, finite exact checks, and the existing internal Lean
development are distinguished. The 464 audited Lean declarations and
246 Python test groups are historical cumulative counts through cycle 12.
The rational, structured-search, and arithmetic-reduction work adds no Lean declaration.
Compiling this report does not replay all historical research tests.
The earlier arithmetic component retains its historical receipts. The
five further rounds contain fifteen newly run component checkers, exact
receipts, and independent ordinary-proof reviews in
[arithmetic_rounds/](../collatz_ordinal/arithmetic_rounds/).
No original research source outside that new component was changed.

The subsequent [actual parity component](../collatz_ordinal/actual_parity/)
adds three validation drivers, a C++/GMP exact phase engine, and independently
reviewed ordinary proofs. The older eight trajectories have elementary
bit-by-bit replays and match their prior hashes. The four larger cases
have stored phase encodings and checkpoint values, certified logarithm
enclosures, and exact power comparisons. This continuation changes no
older research source and adds no formal declaration.

The [cumulative parity component](../collatz_ordinal/parity_gap/)
adds five exact drivers, independent ordinary-proof reviews, and 17
frozen artifacts plus their manifest. Its 33,546,240-bit modular scan
and 6,377,328-bit stored-tail audit have overlapping scopes. All 309
previously manifested source hashes are preserved; the component adds
no formal declaration and replays no historical Lean suite.

The [rational-tail component](../collatz_ordinal/rational_tail_progress/)
adds four exact standard-library checkers and independently reviewed
ordinary proofs. Its finite catalogue and 11,256 prefix-boundary cases
are explicit proof certificates; other controls test identities at their
declared finite scopes. All 327 previously manifested source hashes are
preserved. No older research artifact or historical formal count changes.

## Build

From the repository root:

    python3 research_report/check_sources.py
    bash research_report/build.sh

The build prefers Tectonic and otherwise uses latexmk with a complete
TeX Live or MiKTeX installation. Packages are listed in main.tex.
There are no external fonts, figures, shell-escape steps, or bibliography
services. Python 3.9 or later suffices for the source-integrity checker.
Intermediate TeX files, logs, and Tectonic cache are kept in ignored build/.
The compiled PDF is tracked for direct review.

## Provenance and validation

Every source link is pinned to the stated research snapshot.
[source_manifest.json](source_manifest.json) records source and formal
receipt hashes. [check_sources.py](check_sources.py) also validates the
188 artifact hashes recorded across formal cycles 1–11. Hash validation
establishes integrity, not theorem correctness or program refinement.

[REVIEW.md](REVIEW.md) preserves the original manuscript review and records
the established-results, retained-target, definitions-and-directions, arithmetic-reduction, and five-round approximation reviews.
[dependency_review.md](dependency_review.md) explains the allocation.
[report_validation.json](report_validation.json) records the actual build,
reference checks, source integrity, and PDF inspection.

Formal replay is a separate operation using Lean 4.36.0 and the pinned
jech-formal revision d1e620e5f5ba43c73579f1689542a2fde6886944.
See [the formal instructions](../collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md).
The ambient set-theory assumptions and remaining implementation-refinement
gap are stated in the evidence appendix.

The report is maintained from `main`; this research continuation is on
`research/arithmetic-reductions`, based on merged main at `bf557f5fc9e5`.
Earlier research receipts and formal artifacts remain unchanged. The new
component's artifact manifest records its own notes, scripts, exact receipts,
and proof review.
