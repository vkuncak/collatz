# Expository foundations and source audit

Date: 7 December 2026. Baseline: merged main at
93b82bca7f1807dd99fbf640a0cddbb70168fb26.
The earlier research snapshot remains
5aa9ecca337797b289f2be1b7ca39d30a1261b7a.

This component supports a global expository revision. It supplies short,
self-contained background proofs, worked examples, exact finite controls,
and a selected literature comparison. It does not claim new Collatz
coverage, general automatic-word irrationality, or a formal proof.

## Shared theory

- dyadic/: rational denominator dynamics, finite parity cylinders,
  Q/Phi conjugacy, rational binary expansions and orbit periodicity.
- approximation/: height versus divisibility, continued fractions,
  Hensel lifting, algebraic-height bookkeeping, and deep theorem scope.
- words/: factors, one-sided Morse–Hedlund, mechanical words,
  substitution examples, commutation, and formal Padé approximation.
- counting_and_ranks/: elementary density-one first descent and
  natural or lexicographic termination ranks, with finite controls.
- literature/: dated rStation source and audit records.

The report contains the complete exposition and proofs. Component notes
record the source locations, examples and validation boundaries. Finite
checkers validate their finite inputs; none proves an infinite statement
by sampling.

## Research branch organization

The common exposition is on docs/expository-foundations.
Three continuation branches inherit it:

| Branch | Concrete obligation |
|---|---|
| research/inverse-certificates | Construct an infinite residual reduction family outside the fixed inverse descriptions already excluded. |
| research/actual-parity-balance | Prove a sufficient growing-endpoint odd-count or crossing bound for the actual residual tail. |
| research/structured-parity-approximation | Make height versus precision apply to arbitrary bad prefixes, or prove an actual finite complexity premise. |

Each continuation has its own direction note. Branch notes distinguish
established dependencies, proposed lemmas, and literature claims awaiting
independent audit. The shared exposition does not assume those future
claims.

## Preservation and review

All earlier research artifacts remain unchanged. Existing report theorem
labels are retained; the paired-block example was moved to its own chapter.
The three background components received independent proof reviews.
The root counting and rank chapters were independently reviewed by the
dyadic component author. No new Lean declaration or historical Lean replay
is claimed.
