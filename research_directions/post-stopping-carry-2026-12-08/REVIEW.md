# Internal review of carry after the adaptive stop

Date: 8 December 2026. Parent main:
`4a8096f4d986e6d04879616b3adec24a1005d384`.

## Method and mathematical checks

Three assistant tasks developed the renewal, precision, and residence
results with separate file ownership. The lead read all three complete
proofs, checked their original-source hypotheses and interaction, and
prepared the synthesis. Each main contribution was also read by an
assistant other than its author. This is internal mathematical and
implementation review, not external peer review or formal verification.

The renewal review checked the exact overshoot entry, positive-increment
maximization, terminal undershoot, truncated final block, and telescoping
over visits `p,...,q`. The exposed carry subtracts the contribution at
`p`; that subtraction is retained in both the weighted and short-block
certificates. The constants `211/19440` and `361m-8440` were independently
recomputed. Scalar Yu redundancy applies only to later guarded positions
and parity runs contained in the retained continuation; it excludes a
crossing run that begins before the first stop.

The precision review checked the sharp added-carry maximum, the original
normalization, terminal-oddness bit, exact overshoot cylinders, and the
uniform enlarged-budget theorem. The intermediate power inequality is
nonstrict at `h=0`, with final strictness supplied by the phase factor.
The horizon estimate proves the enlarged stop is still before `q`.
The credit algorithm uses exact rational arithmetic and does not assert
that refinement always advances the actual word.

The residence review checked the normalized-state identity
`y_i=Gamma_i(2^L+e_i)`, the narrow strip diameter, the mechanical-factor
dictionary, and doubled ternary divisibility of equal-past-word odd
endpoints. The inherited distinctness theorem is used only under its
guarded-prefix and retained-horizon hypotheses. There are `v-k` eligible
endpoints in a run of `v` visits, giving `v<=2k+1`. The same dictionary
can be shared across disjoint intervals at one level.

Detailed independent review notes are
[renewal](precision/RENEWAL_REVIEW.md),
[residence](renewal/ARITHMETIC_REVIEW.md), and
[precision](arithmetic/PRECISION_REVIEW.md).
Additional independent precision and residence reads are recorded in
[the dynamics reader's precision note](renewal/PRECISION_REVIEW.md) and
[the precision reader's residence note](precision/ARITHMETIC_REVIEW.md).
Each note records the actual version read and its scope.

## Clarifications during review

- The residence theorem explicitly assumes a guarded actual prefix
  through the interval's last state. Guardedness of an isolated segment
  alone is not substituted for the global carry bound used in its strip
  diameter.
- The ramp application counts only the tail visits strictly after its
  boundary. This gives the conservative lower bound `35L/24-18` and
  threshold `89L>10152`, avoiding a boundary-index convention.
- A carry ending at `e_(b+1)` uses the coefficient at `b`; it does not
  establish a guard at `b+1`.
- An enlarged source-precision budget can stop at the same valuation.
  The precise advance condition is `Omega<=R`; extra bits are not
  advertised as extra odd steps.
- A refinement that adds no visit forces immediate algorithmic halt
  under the maximal-budget policy. Arbitrary permitted submaximal
  refinements need that qualification; a finite cap also makes
  termination explicit.
- The crossing utility originally doubled its extra-bit queries and
  could report a non-power-of-two cap without querying that final cap.
  Independent review found the concrete `j=6, B=0, cap=3` case. The
  decoder now clips its last query to the actual cap, with targeted
  regressions. The credit utility also rejects a cap below its already
  decoded initial budget. The original default-cap controls and the
  proofs were unaffected.
- The base measurement distinguishes the first odd checkpoint below
  the target from the earlier shortcut state in the final halving run.
  Both times use the clock starting at `2z`; neither is silently
  substituted for the full trajectory clock starting at the original N.
- The original source, target, coefficient, and incoming carry persist
  across every renewal and refinement. Neither method restarts the
  coefficient at one.

## Status of the results

The constant-slack residence theorem and its full delayed-ramp exclusion
are actual guarded-source statements with inherited distinctness as an
attributed input. The earlier bounded ramp remains a valid formal
construction, including preservation of its protected prefix. Its full
actualness was never part of that construction.

The enlarged-precision theorem is a uniform upper bound on the actual
prefix it defines. It is not a uniform lower bound on how many new
checkpoints lie in that prefix. Fixed-cylinder counts cannot remove an
exceptional source branch selected by the ordinary parameter.

The weighted renewal estimate is an upper bound under actual guards.
The short-renewal count `40*B_4<=m`, or its sharper undershoot version,
is an unproved sufficient source premise. The residence restriction
does not itself establish that count or bound all changing-slack carry.

The full-cut upper target, unrestricted central-band exclusion, and new
actual nonbase descent remain open. The report states these limits
alongside the positive exclusion and continuation results.

## Verification and preservation

The aggregate driver runs only this component's three exact-control
suites and checks all 821 frozen parent research sources. It preserves
the 188 historical formal-artifact hashes and the recorded scope of
464 public declarations. Repeated executions are not added again to
the evidence count. Uniform conclusions use written proofs, not finite
experiments or the wording of progress messages.

The base source is materialized for finite controls; nonbase controls
use modest fixed modular precision. The base's previously known descent
and the low-carry refinement example are separate measurements. No
nonbase full trajectory, historical suite replay, or new Lean replay
is claimed. The inherited Yu, rotation, and Rhin dependencies retain
their previous attribution and source-access scope. Report build,
source URLs, preserved statements and proofs, and rendered pages have
their own integration record.
