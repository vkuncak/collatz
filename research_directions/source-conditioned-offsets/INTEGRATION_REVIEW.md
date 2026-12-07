# Integration review: source-conditioned offsets

Reviewed on 2026-12-07 by the source-arithmetic assistant component.
This is an independent mathematical cross-review within the working team,
not external peer review or formal verification. The repository was read only.

Repository reviewed:
`/workspace/scratch/bfca78c554f6/collatz-source-conditioned`.

## Outcome

The mathematical integration passes. I found no new substantive proof error,
lost hypothesis, invalid source transfer, or notation collision in the eight
requested sections. The reviewed results remain ensemble statements and do
not assert actual residual descent or typicality of a prescribed integer.

One unresolved cross-reference was present during this read:
`sourcewindow:appendix` in `sections/source_cylinders.tex`. The intended target
is `sourceinterval:subsection`, and the parent is already correcting it.

The closing proof-program section still describes the predecessor
first-passage branch. Its conclusions are correct, but it currently has no
reference to the new source-cylinder section and its final achievement list
does not mention exact partial conditioning, the logarithmic-precision
extension, ordinary-source equidistribution, or endpoint windows. A short
update would make the report's conclusion reflect the integrated results
and the sharpened remaining one-word precision gap. This is an expository
integration issue, not a mathematical contradiction.

## Files and dependencies checked

Read completely:

- `research_report/sections/source_cylinders.tex`
- `research_report/sections/source_cylinders_core.tex`
- `research_report/sections/source_logarithmic_precision.tex`
- `research_report/sections/source_equidistribution.tex`
- `research_report/sections/real_offsets_moments.tex`
- `research_report/sections/real_offsets_profile.tex`
- `research_report/sections/source_equidistribution_proof.tex`
- `research_report/sections/source_interval_windows.tex`
- `research_report/sections/source_arithmetic_appendix.tex`
- `research_directions/source-conditioned-offsets/EXACT_FIBERS_AND_LIMITS.md`

Also checked the first-passage definitions, main input order, closing proof
program, bibliography entries, and the previously established parameter
isometry used in the supplementary note.

A recursive input scan starting at `research_report/main.tex` found 57
included TeX files, no duplicate labels, and no missing reference other than
the already identified `sourcewindow:appendix`. Every new `\source{...}`
target exists. Both new citation keys, `vervaat1979` and
`diaconisfreedman1999`, are present in the bibliography.

## Transfer of the reviewed proofs

### Exact source cylinders

The strict cut `T_p<h`, the censored next valuation, empty-fiber cases,
adjusted total `u=s-h+1`, and uniform adjusted-composition law have been
transferred correctly. The fixed translation retains its exact real and
modular meaning. The even/odd censoring distinction and rational-restart
integrality criterion remain intact.

The Fourier conclusion has the correct adjusted-depth restriction `k<=m`
and compact supercritical adjusted-mean hypothesis. It is obtained from an
exact law, not by dividing an oscillatory expectation by a rare probability.
The linear-precision corollary keeps a strict gap above `log_2 3`.

The high-conductor obstruction is stated for Fourier magnitude. No
unjustified convergence of the translation phase is claimed. Its range is
compatible with both the adjusted-depth theorem and the later logarithmic
extension. The finite mean-two counterexample keeps all five parameters
and its explicit rational certificate consistent.

### Logarithmic source precision

The joint geometric-space conditioning, exact falling-factorial mass,
terminal-block pair erasure, and odd-length suffix handling remain correct.
The deleted-factor bound uses a damping parameter fixed independently of
the requested decay order. The proof divides only after obtaining a new
nonnegative majorant. It proves all conductors by separating `k>=n/2` from
the exact-suffix argument at smaller conductors, and handles the finitely
many small lengths only on nonempty fibers.

### Ordinary source representatives

The terminal oddness bit is retained in the source modulus `2^(u+1)`.
The CRT character identity has the correct `(-1)^t` factor, inverse of two,
and real correction. The reduction of an integer frequency to conductor
`3^(m-v_3(t))`, polynomial cutoff, and Fejer discrepancy estimate agree.

The wrapped-source translation uses modular division by three. Its
noninjectivity is stated, and the ordinary-interval upper bound follows
only from the image interval. The logarithmic-precision corollary derives
unwrapped equidistribution directly from original-depth Fourier decay;
it does not infer it from the wrapped map. Factoring the deterministic real
phase of `Delta` correctly avoids any need to bound `Delta` itself.

The additive discrepancy is explicitly compared with one selected word,
so no pointwise transfer is asserted.

### Real offsets and residual resonances

The uniform fractional moment and tail arguments remove the potential
square-root conditioning loss by a prefix/tail split. The finite-sampling
comparison, logarithmic truncation, characteristic-function approximation,
non-atomicity, and exact moment criterion transfer unchanged.

The residual-source character cancellation is exact. The use of the
existing constant-run estimate to obtain `b=O(r)`, the floor in
`m=floor(17L/8)`, both exponential ratios, and the error from the remaining
source phase are consistent. The theorem clearly labels the formal
endpoint as potentially nonintegral and does not identify it with the
actual selected trajectory. The supplementary mean-free support bound has
the correct coset size and exponent.

The two perpetuity citations are used as background only. The elementary
properties needed in the report are proved, with no priority, density,
tail-asymptotic, or large-real-frequency decay claim.

### Modular progressions and integer endpoint windows

The new proof passes. The normalized indicator Fourier `l1` bound is valid
for unit and nonunit progression steps: passing to modulus `M/gcd(d,M)`
preserves that norm. The low-conductor contribution is exponentially
small, and the high-conductor sum costs only a factor of order `k`.
Thus it does not illegitimately sum exponentially many atom estimates.

For the endpoint corollary the source term vanishes modulo `3^k` because
`k<=m<=n`. An integer endpoint in a window contributes exactly the stated
number of integer residues. The text explicitly excludes the incorrect
identification of an arbitrary real interval with that residue set.
Exact Syracuse admissibility is used only as a subset of the bounded joint
event. The final conversion to a word count and its precision limitation
are correct.

## Notation and scope

The reciprocal uses of `kappa` elsewhere in the older report do not collide
here: the preceding first-passage section explicitly resets it to
`log_2 3`, the preceding renewal appendix does the same, and the new moment
and profile appendix specifies `log_2 3` directly. Source residues,
positive real dyadic offsets, and their reductions modulo powers of three
are kept distinct. Reuse of `lambda` is local to separate arguments.

A minor optional wording improvement is to write `m -> infinity and
s/m -> mu` in the fixed-prefix factorial-ratio sentence in
`real_offsets_profile.tex`; the asymptotic regime is already clear from
the surrounding lemma and subsequent theorem.

The new main wrapper and appendix wrapper accurately describe their
dependencies. The concluding precision discussion correctly treats every
decay exponent as fixed; it does not choose an exponent depending on the
word length without controlling its constant.

## Supplementary exact-fibers note

`EXACT_FIBERS_AND_LIMITS.md` is mathematically sound as supplementary
material. Its content follows from exact finite counting and previously
established coding, without an independent randomness assumption:

- The `s+1` parity positions include both odd endpoints. Fixing the first
  `h` inputs leaves `J=s-h` positions with exactly `R=n-k_0` ones.
- The hypergeometric formula and exponential tail use valid factorial
  moments. All feasible partial counts are realized, so the stated
  prefix-only universal certificate has the claimed necessary and
  sufficient condition.
- At `h=s` a nonempty fiber has one candidate; the terminal bit at `s+1`
  can reject it but cannot add any freedom. The entropy expansion is
  correctly restricted to compact mean intervals in `(1,infinity)`.
- Distinct words have distinct exact-source residues. Counting each
  residue separately gives the stated ordinary-interval error and its
  limitation on short intervals.
- The known isometry of `v -> H_(2v+epsilon)` pulls
  `H=2^b*y` to one parameter class modulo `2^(b+s+1)`, hence one
  index class modulo `2^(b+s+2)`. The modulus shifts are correct.
- A measure supported on at most `R` residues has the stated total
  variation lower bound against any mixture with the uniform atom bound.
  This excludes full-law transfer on those sparse scales, while leaving
  selected-event estimates possible.

For traceability, the supplementary note could name
`collatz_ordinal/actual_parity/structure/STRUCTURE.md`, Theorem 1
(report label `parity:isometry`) where it uses the parameter isometry.
No mathematical change is required. Keeping this finite-counting material
supplementary avoids expanding the main narrative with a second exposition
of the exact cylinder law.

## Remaining status

No result reviewed here proves the residual balance target, exact-source
first passage, or the Collatz conjecture. The integration preserves that
boundary throughout. A source-form or ordinary-height argument that
eliminates the final bad completion is still missing.

## Integrator resolution

The unresolved reference was changed to `sourceinterval:subsection`.
The final proof-program section now cites the source-cylinder results and
states the additive count-error obstruction and single-word target.
The supplementary isometry provenance requested above was added.
The later ensemble-descent corollary has a separate review record.
