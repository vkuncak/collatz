# Internal review of actual carry upper bounds

Date: 8 December 2026. Parent main:
`d0f5c28f4d1c4d38492347faa4603fc5eb983255`.

## Review method

Three assistant tasks developed the source-dynamics, precision, and
cofactor-arithmetic results in parallel, with separate file ownership.
The lead developed the cut transport and full-endpoint upper bound.
Each main result was read by an assistant other than its author; the
lead also read all three main component proofs. These are internal
mathematical and implementation reviews, not external peer review or
formal verification.

| Contribution | Independent reader | Checks |
|---|---|---|
| Actual initial carry | Precision task and lead | Strict terminal valuation budget, positive-increment refinement, geometric sum, exponent constants, empty window, final carry index, integer window, actual-state correction, changed normalization of substitute controls. |
| Adaptive stopped carry and precision | Arithmetic task and lead | Sharp cumulative budget, stopping definition, automatic guards, stop before the cut, containment of the source window, extra terminal bit, exact modular source evaluation, stopping-word bijection, parameter pruning, prefix-certificate threshold and scope. |
| Adjacent-cofactor upper certificate | Dynamics task and lead | Pair injectivity, two added group ranks, ordered coset-pair count, integer layer parameter, weighted upper estimate, exact constants and thresholds, fractional-coverage quantifiers, gcd and reduced-height calculations. |
| Cut transport and full endpoint | Dynamics task | Exposed index shift, empty remainder, error `1/5`, upper-band coefficient expansion, first increment subtraction, constants `1451/108` and `7183/540`, full-endpoint-only hypothesis, strict threshold margin 176. |

Detailed records are
[the dynamics review](precision/DYNAMICS_REVIEW.md),
[the precision review](arithmetic/PRECISION_REVIEW.md),
[the arithmetic review](dynamics/ARITHMETIC_REVIEW.md), and
[the transfer review](dynamics/TRANSFER_REVIEW.md).
They bind the versions read and distinguish written proof review from
finite controls. The lead checked the general source contracts and
the integration of these conclusions.

## Clarifications made during review

- The layer parameter in the cofactor certificate is explicitly an
  integer. The step from an unselected index to `delta>=h+1` uses this.
- The precision budget is a nonnegative integer; the sharp maximizing
  word and residue decoder use that hypothesis.
- A prefix upper bound does not assume its actual future attains the
  critical total or endpoint. Those hypotheses are added only where
  needed for the full-band upper estimate or its exclusion consequence.
- A carry ending at index `p+J+1` uses the contribution at checkpoint
  `p+J`; it does not by itself establish the next target guard.
- The stopping decoder determines the index of the next budget-crossing
  step and the carry before that crossing, without determining that
  next valuation.
- The stronger integer window `J_r` is used consistently in the new
  initial and adaptive upper results. The earlier weaker certificate
  remains preserved in its frozen component.

## Claim boundary

The early carry theorem is an unconditional prescribed-source statement
on its stated growing window, with the inherited Yu consequence as an
attributed input. The adaptive stopping theorem also needs no later
guard. Their proofs do not certify a positive fraction of the full
exposed horizon.

The propagated full-cut upper bound assumes guards through the cut.
The stronger band-derived estimate additionally assumes the full actual
critical central endpoint. Both upper bounds remain too large for the
desired contradiction.

The adjacent-cofactor theorem is a conditional upper certificate.
Neither its group/coset coverage premise nor a small-rank description
of the late actual cofactors is proved. Coverage of two neighboring
cofactors is not the shifted-state coverage in the preceding component.
No inference from a short source formula to low rank is made.

Fixed-precision source-word counts are exact. They do not give a
pointwise moving-horizon bound for a particular ordinary parameter.
The actual substitute-source control changes both the source and its
initial normalization; it is not a counterexample to the canonical
target. Formal real central-band controls remain formal.

The required uniform upper bound `e_(q+1)-e_(p+1)<=m/60`, unrestricted
central-band exclusion, and new actual nonbase descent remain open.
The report must state this outcome as explicitly as the positive
initial estimates.

## Verification and preservation

The aggregate driver runs only this component's targeted exact suites
and binds their results. Repeated runs are not counted as new evidence.
It verifies all 796 frozen parent source hashes and 188 historical
formal-artifact hashes, retaining the earlier scope of 464 recorded
public declarations. Finite tests do not prove the uniform statements
or the imported Yu, rotation, and Beukers--Schlickewei theorems.

No historical research suite or Lean proof is replayed. The base source
is materialized for exact controls; nonbase controls use finite modular
residues, not a full nonbase trajectory. The historical relocation
ledger and frozen receipts are preserved. Report build, source URLs,
transcription, and rendered-page checks have a separate validation
record after integration.
