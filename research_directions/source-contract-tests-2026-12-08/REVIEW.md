# Integration review of the source-contract continuation

Date: 8 December 2026.
Baseline: `abc7ae71ba8f1faf64fef0bebf50321d7aca5ab6`.

## Outcome

The two new mathematical notes satisfy the current workplan's requirement
to identify quantitative consequences or concrete obstructions, while
preserving the exact source, original target, horizon, and proof status.
They support a conditional central-band exclusion criterion and a theorem
about finite decoder cylinders. Neither supplies the missing uniform
source-specific crossing or occupation bound.

The notes were developed in parallel, reviewed by the lead integrator,
and checked by a second assistant independently of each note's author.
The separate records are [AGGREGATE_REVIEW.md](AGGREGATE_REVIEW.md) and
[DECODER_REVIEW.md](DECODER_REVIEW.md). These are internal assistant reviews,
not external peer review or formal verification.

## Aggregate result: the implication and its direction

The loss calculation fixes the original sixteen-step prefix, the critical
total, and the declared central band. It fixes no suffix. At the critical
total, every prefix respecting the barriers has a positive formal upper
completion, so no additional suffix assumption is hidden in feasibility.

The integrator independently checked the normalized threshold

    T = (2/3)H_(m-1) + 62/3 - 2/Gamma - 4/(3 Gamma_p),

its strict constant bounds, the floor error at the three-quarter cut,
and the conversion from the weighted shallow-slack mass to a count.
The exact 53-block comparison and remainder estimates provide a stated
uniform proof for all phases and lengths. They are not a trajectory
sampling argument.

The endpoint implication has the correct direction: an actual endpoint
inside the declared band cannot exceed the refined formal maximum. It
therefore forces failure of the strict loss test and hence the necessary
occupation lower bound. A source-specific upper bound below that lower
bound would exclude this band; it is not proved in this continuation.

The passage from shallow slack to `[N,17N)` uses every earlier barrier,
including `Gamma_0>1`, to bound each offset summand. It retains
`i<=3L-2` and counts visits with multiplicity. It does not assume a
no-return theorem, distinct states, or the converse implication from a
visit to shallow slack. The explicit threshold is nontrivial for all
later members of the certified progression; its base member is handled
separately by actual infeasibility.

## Decoder result: exact local information and remaining global conditions

The integrator independently checked the three dyadic divisions leading
from the checkpoint isometry to `h(j)`, the pair map
`h'=(9h+epsilon)/8`, and the uniqueness of each finite pattern's residue
class. The cylinder count supplies a density in the parameter progression
for each fixed pattern length, without an independence premise.

The full decoder's low `3q` bits equal `-9h`. The correction involving the
trailing word is divisible by `2^(3q)`, including the empty-word case
because the candidate endpoint is odd. After the local rounds, the
remaining congruence is exactly the trailing word's source condition
including terminal oddness. An integral even endpoint is rejected by an
explicit control. Exact equality with the requested endpoint remains a
separate test.

Each actual pair-prefix occurrence retains the original target: completed
pairs multiply the coefficient by `9/8`, and the largest temporary factor
loss is `3/4`, starting from `Gamma_p>24`. This direct guard calculation
does not extend the report's arbitrary-word finite-horizon equivalence.
The note explicitly prohibits exchanging the fixed-pattern quantifier for
a parameter-dependent growing pattern, or treating these prefixes as full
critical-total survivors.

## Base-case and implementation review

The new contract verifier checks sharp upper completions and all exposed
loss indices against direct enumeration of small classes. It also includes
feasible zero-loss and maximal-loss formal controls, separating those
controls from actual-source statements.

The `r=4` check retains the canonical original clock, not a restarted
residual clock. Its first infeasible odd checkpoint is 216, before the
declared cut 263. Direct shortcut replay independently identifies first
coefficient crossing and first descent at time 604 with odd count 381;
the available safe odd-count budget is 1024. These are finite results for
one progression member.

Later progression members are evaluated only through modular finite
prefixes. The modular routines reduce the nested exponent at the correct
precision before division and explicitly reject insufficient source
precision. The decoder checker compares independent base-three and
base-nine source formulas and checks the complete extra oddness bit.
No astronomical full source or growing horizon is represented as having
been computed.

## Verification and integration boundary

The new verifiers and their exact receipts are recorded in
[validation.json](validation.json). The frozen report integrity checker
also verifies 694 source hashes and 188 historical formal-artifact hashes.
Those integrity checks do not replay the historical Python suites or Lean
proofs. All nine explicitly cited theorem and definition labels were
checked against the existing TeX sources.

Only the new component, the root orientation paragraph, and
`CONTINUATION.md` are proposed for this branch. The report PDF, frozen
research sources, and historical verification receipts keep their existing
contents. No unrecovered progress announcement is used as a premise.

The next concrete obligation is the source-dependent occupation upper
bound, a growing-length decoder restriction with endpoint transfer, or
another independently justified sufficient crossing condition. The broader
safe-budget objective and all remaining carry/total/parameter extensions
remain explicit in the continuation checkpoint.
