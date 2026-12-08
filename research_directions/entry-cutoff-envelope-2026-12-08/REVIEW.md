# Independent review and verification scope

Date: 8 December 2026.

The cutoff proof has independent mathematical and implementation readers.
The [strategy review](review/STRATEGY_REVIEW.md) accepts its statements with
their retained hypotheses; [bindings](review/strategy_review.json) identify
the final proof, fragment, checker, receipt and dependencies. The 36,873
primary cutoff controls and 12,037 independent cutoff-review controls are
reported separately. Replaying a canonical suite does not add another count.

The review checked both scalar maximizing lengths, the phase-dependent
switch, the permanently short endpoint for D>=9, exact phase compensation,
the threshold 658614, and the coarse 910-word guarded vocabulary. It also
checked that the D7 and D9 source premises concern different anchor classes
and that the full endpoint contract remains an additional hypothesis.

One draft verification claim was corrected: the guarded formal profile
violating the source budget is an inherited obstruction, not a new
trajectory test in this checker. The note now attributes it explicitly.
The scalar endpoint negative controls are newly executed here.

The arithmetic note has an independent [strategy review](review/ARITHMETIC_REVIEW.md)
and [bindings](review/arithmetic_review.json). Its 5,969 primary controls
and 5,356 independent review controls remain separate. The lead separately checked the affine suffix extrema, the
length-two interval counterexample, completed terminal-charge lower bound,
cofactor normalization, oddness, reduced rational height, and exact
source congruence. Formal endpoint intervals are necessary filters; an odd
integer in an interval is not claimed to be an attained endpoint.

The aggregate verifies all final bindings and preserved source bytes.
Uniform mathematics rests on written proofs, not the finite controls.
No unrestricted source-count theorem, universal coverage result, Lean
replay, nonbase full trajectory or external peer review is claimed.
