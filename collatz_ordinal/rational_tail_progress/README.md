# Rational approximation of structured parity tails

This continuation starts from unmerged commit
`9fcc6f13b8e6c853f19e198d641147dfb785e16c` on
`research/arithmetic-reductions`. Earlier research components are frozen.
It develops rational approximation of actual or proposed parity tails;
it does not establish the still-open uniform residual odd-count bound.

## Established results

| Result | Exact scope | Proof and certificate |
|---|---|---|
| Cancelled Thue–Morse product approximants | `P(2^p/3^s)` is irrational for every `p>=1`, `0<=s<=p`; no expansion or density restriction | [Padé results](pade/RESULTS.md) |
| Complete binary code classification | A nonempty binary Thue–Morse code pair has a rational seed exactly when its code words commute | [Structure results](structure/RESULTS.md) |
| Finite rational-height bound | Every noncommuting pair has an explicit agreement bound linear in the logarithmic height of a rational target | [Padé catalogue](pade/pade_catalogue.json) |
| Actual `4L_r` disagreement | For every residual index, the actual checkpoint tail differs from the designated `110/1110` pattern within `4L_r` bits | [Padé results, Section 5](pade/RESULTS.md) |
| Arbitrary prefix replacements | Every length-`d` replacement of the designated pattern disagrees with the actual tail by `4(L_r+d)` | [Coverage results](coverage/COVERAGE.md) |
| Infinitely many defects | Uniform logarithmic Hamming separation; rational seeds cannot have successive defect-endpoint ratios with limsup greater than four | [Coverage results, Sections 4–5](coverage/COVERAGE.md) |
| Primitive substitution codes | All injective, equal-length binary codings of `v_2(n+1) mod k`, `k>=2`, have irrational seeds, with explicit finite shift/prefix bounds | [Substitution results](substitutions/RESULTS.md) |
| Factor complexity | A non-eventually-periodic rational-seed word has liminf factor-complexity slope at least `log(2)/log(3/2)`; every Sturmian seed is irrational | [Structure results, Section 2](structure/RESULTS.md) |
| Conditional actual descent | At most `4L_r` distinct length-`(4L_r-1)` factors in the first `8L_r` actual tail bits forces descent by `5L_r+6` | [Structure results, Section 3](structure/RESULTS.md) |

The Padé catalogue contains 41 explicit integer polynomial pairs. The
checker verifies their degrees, coefficient norms, initial errors, and a
polynomial identity modulo two that controls every later error coefficient.
The infinite error estimates therefore do not rely on extrapolating a
truncated series or assuming a symbolic solver is correct.

For the uniform prefix-replacement theorem, the catalogue covers all
`L_r+d>=2241`. An exact finite certificate handles the remaining 11,256
`(r,d)` pairs. Only the replacement equal to the actual prefix can survive
the initial comparison, so this certifies every replacement without
enumerating `2^d` words.

## What remains

The sufficient target is still

\[
A_r(4L_r)\le\lfloor17L_r/8\rfloor.
\]

The stronger endpoint proposal
`(E_r^+(4L_r))^2<=8rL_r` for `r>=6` is also unproved uniformly.
The already certified all-index window `q<=8192` remains unchanged.

Relative to the designated expanding word, the count target requires
net `1 -> 0` corrections of at least
`A_W(4L_r)-floor(17L_r/8)`, which is at least `(41L_r-8)/56`.
The new Hamming theorem forces one unsigned disagreement at this
horizon. It supplies neither the required direction nor a linear
number of corrections. Highly irregular imbalanced prefixes need not
belong to any of the excluded structured classes.

The next useful approximation lemma should supply a controlled rational
certificate for an arbitrary bad **actual** prefix, or force enough
signed corrections. A single late defect already introduces a rational
translation whose logarithmic height is linear in its position; the
height cost cannot be ignored by counting only the number of edits.

## Reproduce the finite certificates

From the repository root, run:

```sh
python3 collatz_ordinal/rational_tail_progress/pade/verify_pade.py
python3 collatz_ordinal/rational_tail_progress/substitutions/verify_substitutions.py
python3 collatz_ordinal/rational_tail_progress/coverage/verify_coverage.py
python3 collatz_ordinal/rational_tail_progress/structure/verify_structure.py
```

All four checkers use the Python standard library and exact arithmetic.
The optional `pade/generate_catalogue.py` uses SymPy to regenerate the
catalogue; it is not needed to verify it. The receipts give finite scopes
and source hashes. The infinite claims rely on the supplied ordinary
proofs, with independent reviews recorded in `proof_review.json`.

`structure/SOURCES.md` audits the primary literature and credits
overlapping public working notes. No novelty, generic automatic-word
classification, transcendence theorem, or Collatz proof is claimed.
No Lean declaration is added and no historical Lean suite is replayed.
