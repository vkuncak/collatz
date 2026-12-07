# Cross-review of the integrated trajectory-bridges section

Reviewed in full:
`/workspace/scratch/bfca78c554f6/collatz-trajectory-bridges/research_report/sections/trajectory_bridges.tex`.

**Status: passed after the specific clarity and scope edits below.** No claim
in this section establishes the conjecture or a uniform residual-family
descent bound. The substantive new height-band consequence is proved from
the existing first-crossing estimate within its actual stated budget.

## Covered mathematical claims

1. **Ordered finite dictionary.** Checked the recurrences for `B`, `Q`, and
   `t`, the endpoint/source congruence including its extra oddness bit, inverse
   anchor identity, correction-product telescoping, and the equality between
   chronological sum and scaled slack occupation. These are identities, not
   independent source restrictions.
2. **Guarded height bands.** Checked both bounds and the use of `D+1` formal
   even letters. Their last letter is a first coefficient crossing, with the
   same odd count `K<=4L`. The existing offset proof applies to formal words;
   it does not require pretending the added letters are actual parities.
   The full earlier guards are necessary hypotheses and are retained.
3. **Original-target coordinate.** Checked
   `D_N = 1-(z+R_n(-N))/(Gamma_0*N)`, the descent equivalence, and the same-word
   inverse-anchor interpretation. Fixed-anchor real limits use the
   nonrepeating-orbit hypothesis and do not rule out other inverse words.
4. **Worked actual/formal comparison.** Checked the table's totals, barriers,
   even checkpoint 17, first noninteger checkpoint 18, and denominator
   exponents against the exact controls. Checked the persistent defect
   recurrence and its integral-center precision consequence. The raw
   precision anomaly at even checkpoint 17 is not mistakenly called an
   improved actual odd approximation.
5. **Carry/suffix comparison.** Checked the terminal and middle-gap scaling,
   the distinction between an actual suffix and an unattained source-to-suffix
   middle, and the endpoint decoder's first barrier failure at index 216.
   The actual source's shortcut descent at 604, odd descent at 605, and
   arrival at 1 at time 1306 are supported by the independently rerun trace.
6. **Center-defect and primitive-word claims.** Checked the shifted-block and
   completion-difference identities; the use of commuting affine maps,
   equal-length parity cylinders, and primitive word commutation; and the
   finite `v2(dy+u)-1` budget. These assertions use explicit periodic anchors,
   not the rationality/periodicity conjecture for arbitrary dyadic rationals.
   The defect-tail telescoping series is absolutely convergent because
   `sum(t_i)<infinity` bounds its singleton total variation.
7. **Rational-cycle shadow family.** Checked the closed forms, exact `(1,2)`
   valuations, exit valuation 3, finite survival above its own starting
   point, and the fixed/phase-center distinction. No termination theorem for
   the entire parameterized family is asserted after the opening correction.
8. **Paired-center arithmetic.** Checked coprimality of odd parts, the three
   dyadic-valuation alternatives, impossibility of simultaneous ternary
   cancellation, and the denominator/precision conclusions. For the product
   corollary, the fixed residual source, hypothetical nonrepeating orbit,
   full height-band hypotheses, and `v3(y-N)<n` condition are now explicit.
   The extra ternary numerator factor at `v3>=n` is correctly excluded.
9. **Symbolic least counterexample.** Checked the least-source argument,
   inverse integrality/height inequalities, separate cycle treatment, and
   the correct distinction between pointwise orbit conclusions and
   density-one results. The shifted-prime statement is restricted to fixed
   centers `c>1` as required by its source theorem.
10. **Infinite slack.** Checked summability, `Gamma_i -> infinity`, and
    `D_i -> infinity` from the chronological real limit, with the source
    normalized to `z`. The finite-budget guard equivalence is not extended
    beyond its range, and no effective slack-escape time is inferred.

## Specific edits made to the report file

- Replaced the opening assertion that neither example is a counterexample
  with “Neither construction supplies a counterexample,” so the shadow-family
  discussion does not accidentally claim its full termination.
- Made the frozen-precision range “From checkpoint 18 onward” explicit.
- Used `xi` for the generic inverse anchor, reserving `A=L+2` for the
  residual-family odd-count parameter.
- Required all height-band hypotheses in the critical target-product
  corollary; critical total by itself is not a substitute for prior guards.
- Made fixed residual parameter `r` explicit in that approximation argument.
- Made the starting point of the infinite chronological coordinates explicit
  and selected normalized source `z` for the residual slack conclusion.
- Restricted the general adjacent-pair prime-escape sentence to fixed centers
  `c>1`, avoiding an unintended extension to the exceptional center `1` or
  arbitrary rational centers.

## Verification already available

`cross_coordinate_receipt.json` records 1,224 exact guarded height-band
checks, the finite coordinate and two-center identities, and frozen J71
precision. `comparative_trace_independent_review.json` records the successful
independent rerun of the companion trace driver: 23,340 exact checks.

No edits were made outside the authorized section and this draft directory.
