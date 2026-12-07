# Expository foundations: words and formal approximation

## Purpose and status

This component supplies background, not a new Collatz theorem. The
complete proofs are in `research_report/sections/background_words.tex`.
Its role is to make the report's later word and Padé arguments readable
without assuming knowledge of symbolic dynamics or automatic sequences.

The chapter proves:

- The one-sided Morse–Hedlund criterion, including the bound
  `preperiod + period <= n` when `p_w(n) <= n`.
- Exact frequency, factor counts, and complexity for lower and upper
  mechanical words at every slope `0 <= alpha <= 1` and every real
  intercept. Rational slopes are periodic; irrational slopes have
  exactly `n+1` factors and are Sturmian.
- The commutation criterion for two nonempty words by prefix cancellation.
- Equivalence of the substitution and binary-digit definitions of
  Thue–Morse, its cube-freeness, the finite product identity, and its
  Mahler functional equation.
- The finite coefficient-matching formulation of Padé approximation,
  the `[1/1]` example `(1-2z)/(1-z)`, and its exact error
  `v_2(P(z)-R(z)) = 3 v_2(z)+1` for nonzero `z` with positive valuation.
  Functional lifting multiplies the formal order by a dyadic scale.

The deeper converse characterization of every Sturmian word as a
mechanical word is cited as classical background, not reproved or used
as a missing step. The report's applications use only the proved
mechanical-to-Sturmian implication and the factor-complexity definition.
No Hankel-determinant theorem or unrestricted specialization theorem is
introduced.

## Exact scope points

1. All words are one-sided. Eventual periodicity permits a nonrepeating
   prefix. A whole-word factor-complexity bound is distinguished from a
   bound on the factors seen in one finite window.
2. Combinatorial balance means that any two factors of equal length
   differ by at most one in their counts of ones. The frequency can be
   arbitrarily close to one; it is not a half-odd estimate.
3. Mechanical slopes include zero, one, and every rational slope.
   Negative and nonintegral intercepts are allowed. Lower and upper
   rounding conventions are retained, including exact boundary hits.
4. Formal power-series identities are initially coefficient identities.
   Substitution at `2^p/3^s` is justified in the 2-adic topology even
   when the ordinary absolute value exceeds one.
5. A normalized Padé system can fail to have a solution. An error order
   alone does not establish its exact 2-adic valuation: every later
   coefficient must be controlled when a nonunit leading coefficient
   could tie another term. The explicit example has all error coefficients
   even, so the leading term is unique in valuation.
6. The finite catalogue is of type `[d-1/d]`: all 41 frozen entries have
   numerator degree at most `d-1`, denominator degree at most `d`, and
   exact error order `2d`. This merely tightens the previously stated
   numerator degree bound; it does not alter any research theorem's
   numerical constants or proof dependencies.

## Report organization and preserved labels

The former final subsection of `parity_gap.tex` is moved into
`structured_word_obstruction.tex`, under the new section label
`bgapplication:section`. The old section `gap:section` now contains
only the actual cumulative-tail estimates. The moved labels are

```
gap:pade
gap:seed
gap:pade-error
gap:paired-blocks
gap:overlap
```

All 49 original labels in `actual_parity.tex`, `parity_gap.tex`, and
`rational_tails.tex` are retained exactly once. The pinned inventory in
`baseline_labels.json` was extracted from merged revision `93b82bc`.
The checker verifies their preservation over the five owned section
files.

Generic parity distance now points to `bgdyadic:conjugacy`; the cleared
integer comparison points to `bgapprox:integer-bound`. Commutation,
cube-freeness, mechanical factors, and the low-degree Padé error point
to the new background lemmas. Existing result and equation labels are
preserved even when their elementary explanation is now shared.

Root owns integration into `main.tex`, bibliography merging, metadata,
the new paper-part order, and the separate rStation review. This component
does not modify those files or frozen historical research sources.

## Reproducibility

Run

```sh
python3 collatz_ordinal/expository_foundations/words/verify_words.py
```

The standard-library checker uses exact arithmetic. It checks the
finite-state Morse–Hedlund construction on explicitly eventually
periodic words; rational mechanical slopes and boundary conventions;
the exact quadratic-irrational example `sqrt(2)-1`; word commutation;
agreement of the substitution, digit, and finite-product definitions;
exact Padé errors; all catalogue types; and preservation of old labels.
Its receipt gives parameter ranges and hashes. These are controls of
the stated proofs and examples, not finite substitutes for infinite
claims or new claims of formalization.

Published-source access and precise attribution are recorded in
`SOURCES.md`. The three additional bibliography entries are isolated in
`references_additions.bib` for the report integrator.
