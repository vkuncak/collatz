# Independent review of the cumulative-envelope extension

Date: 8 December 2026. Reviewed source:
`../family/ENVELOPE_EXCLUSION.md`.
Reviewed final-source SHA-256:
`0c4bc404c149e484730532317baf002c7967d62435cba97d6de3b899ee024aef`.

This is an internal assistant review by a separate research worker. It is
not external peer review and does not claim Lean verification. The review
used the frozen long-switch and aggregate-loss proofs as mathematical
dependencies and checked the new argument independently.

## Result

**Accepted as an ordinary proof with its stated scope.** The result
strictly extends the formal family covered by the initial-pair theorem.
It does not establish full actual-source coverage or the requested
coefficient crossing. A condition on every cumulative prefix is essential.

## Checks of the proof

1. **General clipped profile.** Both the envelope and the upper barriers
   increase by at least one. Their pointwise minimum therefore gives
   positive valuations; its first position is above the fixed `t`, and
   the join to the remaining upper barrier profile is positive. Every
   nonterminal numerator term increases in its own cumulative position,
   so simultaneous coordinate maxima prove attainment of the global
   formal maximum. The terminal critical total is preserved.

2. **Safe allowance.** The inequality `D<=Delta-1` places each even
   envelope coordinate at least one below its barrier and every odd
   envelope coordinate at or below its barrier. This follows from
   `U_(i+2)-U_i>=3` and `U_(i+1)-U_i>=1`; no averaging assumption is used.

3. **Closed offset.** Pairing the terms at indices `2v+1,2v+2` gives
   `(20/9)(8/9)^v`, whose total is `20(1-rho)`. Including the fixed
   index-zero term and the boundary before the unconstrained suffix gives
   `Lambda/3+(20 Lambda/3)2^D(1-rho)+(Gamma/3)H_tail`.
   The stipulation of at least one trailing valuation is retained.

4. **Strict exclusion.** The exact normalized loss condition has right
   side
   `62/3-2/Gamma+[20*2^D(1-rho)-4/3]/Gamma_p`.
   Since `2^D/Gamma_p<1/2`, it is strictly below `89/3`. The disjoint
   rotation-sum estimate reaches `89/3` when its bracket is `227/5`,
   yielding precisely the numerator constant `2270000`. Strictness is
   preserved at a ceiling equality. The sharper allowance-dependent
   certificate with `152/5` is consistent and recovers the old constant
   at `D=0`.

5. **Source allowance and cut.** The exact maximal allowance is
   `floor((L+18)kappa)-L-59`; the oddness of `L` and `kappa>3/2`
   give its displayed lower bound. The affine cutoff computation gives
   `19062519/34703<550`, so the new exclusion fits the declared cut for
   every nonbase progression member. The base member is kept separate.

6. **Asymptotic two-sided statement.** `Lambda*2^D<1` bounds the
   non-tail contribution uniformly in the growing allowance. The same
   rotation-average lemma then gives the one-third threshold. Below it,
   the minimum profile and the coordinatewise-lowering path preserve
   all upper constraints and positivity; every single-coordinate step
   changes the endpoint by less than `Gamma/6`. This produces a formal
   near-completion for some word in the envelope family, not for each
   fixed prefix or with a proved source congruence.

## Adversarial checks and scope corrections

The initial task wording briefly allowed an interpretation with the bound
only at the final exposed position. That interpretation is false: divisions
can be frontloaded while the final prefix total stays unchanged. The
written theorem explicitly quantifies over every intermediate position,
which resolves the issue. The independent finite frontloading example is
in `review_receipt.json`.

The word "odd" describes the checkpoint convention rather than asserting
integrality of a formal endpoint. The author applied this requested
notation correction and uses `X` for a general formal endpoint. Formal
maximality, integer candidate conditions, and the complete prescribed-source
filter remain separate in the theorem.

The author verifier and its receipt were inspected. They report 13,768
exact assertions across 252 envelope families, including 81 clipped
families, with 19,305 compositions enumerated. This review inspected the
algorithm and receipt; it did not independently rerun that driver. The
separate root integration replay, if performed, must be reported in its
own validation record.

The companion [scattered-slot limitation](SCATTERED_SWITCH_LIMITATION.md)
gives a positive formal word with many more scattered switch slots than
the old exclusion threshold, while its real endpoint lies inside the
central band. It therefore confirms the substantive role of cumulative
placement information in the new hypothesis. It is not a source-exact
counterexample. Its independent finite controls passed 1,259 assertions
over 78 synthetic phase cases; those are labelled separately from the
uniform proof and do not instantiate an astronomical source parameter.

The surviving actual-source case must violate the new cumulative
envelope. The review finds no proof that this violation is impossible,
that these families exhaust all candidates, or that the resulting
condition forces coefficient crossing. Those remain the continuation
obligations.
