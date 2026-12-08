# Independent review of post-stopping source precision

Date: 8 December 2026. Reviewer: renewal/dynamics agent, distinct from
the precision author. Baseline:
`4a8096f4d986e6d04879616b3adec24a1005d384`.

**Result: pass, with the two requested clarifications resolved.** The
complete proof, driver, report fragment, and final receipt were read.
This is internal assistant review, not external peer review or formal
verification. No uniform source-progress or full-cut bound is inferred.

## Reviewed bindings

Paths below are relative to
`research_directions/post-stopping-carry-2026-12-08/precision/`.

| File | SHA-256 |
|---|---|
| `POST_STOPPING_PRECISION.md` | `00a99a92cf8ef7c30a0f1e3b652d52255a767ddbdc683ed48c204d4cec3cc230` |
| `verify_post_stopping_precision.py` | `c1dc3a74b8cb09e3b8ef24b27456761d9f3604f0d5e139242ab44bb69ec51f79` |
| `report_fragment.tex` | `3e2d56795e99c955e168c326ea074aa4f5f63e10846169007246aab920b88d94` |
| `validation.json` | `8ae8c0e27091804068463d3444615ff89393076e7e28b6bfdc16c4b091ad4bc1` |

All seven receipt dependency hashes were independently checked against
the current files. Its category counts sum to **1,432** assertions.
This review did not rerun the author's suite. The final timing corrections
and direct shortcut-replay code were reread after the receipt update.

## Sharp refinement and enlarged precision

For the `k` newly completed visits, the positivity budget
`w_(ell+j)<=B'-k+j` gives the stated geometric sum. Maximizing over
positive `k` gives `2^(B')/3^(ell+2)`, with the maximum at one new
visit. Appending a valuation whose new cumulative total is `B'>B`
really preserves the old stopping word; the following valuation can
then exceed the new budget. This proves the claimed last-bound sharpness
for a fixed stopping cylinder, without claiming sharpness at a chosen
parameter-dependent budget.

The exact inequality `3^53>2^84` gives
`2^R<=2(3/2)^h` for `R=floor(31h/53)+1`. The old contribution is
strictly below `(2/3)2^(-ell)` and the extra contribution is strictly
below `(2/9)2^(-h)`. Thus their sum has the stated strict `8/9` bound.
The proof also covers `h=0`, an empty old word, and a refinement that
adds no checkpoint.

At every new completed checkpoint the original coefficient exceeds
`3*2^(h-1)>1`. This directly gives the original-target guard, including
intermediate shortcut states, with no future-guard hypothesis.
The unchanged-horizon calculation was independently checked:

    d-(2 Delta+1) > 63L/160 + 439/10 > 0.

The first nonbase integer allowance is a certified count of extra
source bits, not a computed enormous residue or a count of new visits.
The exact progress condition `Omega<=R` is essential and is retained
in both the note and the report fragment.

## Overshoot precision and the exceptional cylinder

The crossing total is `B+Omega` relative to the fixed prefix. It
therefore needs `Omega` further bits beyond source precision
`t+B+1` to certify that valuation and its odd endpoint. One bit less
does not complete it uniformly over the old cylinder. The entry
coefficient and its carry contribution retain the factor `2^Omega`;
they are not normalized again at the stop.

The exact lift counts follow from the subsets of the `k` newly exposed
cumulative endpoints. There are `2^(k-s)` refinements with first new
endpoint `B+s`, and one with none. The nested unresolved residues
therefore define a single two-adic exceptional parameter in the fixed
cylinder. The stated relation to its valuation distance has the correct
shift `c=Omega-1`. Its noncoincidence with an ordinary nonnegative
parameter follows from finiteness of `v2(3y+1)` for a positive actual
state.

None of this supplies a bound on that distance at the selected ordinary
parameter or the moving initial budget. The note explicitly avoids
replacing the fixed-cylinder counts by a pointwise density assertion.

## Exact-credit continuation

The coefficient target `T=2^(Delta-h)` is strictly above the initial
decoded coefficient. The exact floor of
`log2((T-A)3^(ell+2))` selects the largest budget justified by the
remaining-credit version of the sharp bound. The proof correctly allows
any smaller safe refinement. Total carry stays below `2^(-h)`, with
the original factor `Gamma_p` retained.

For `h>=2`, every included positive contribution is below `1/4`, which
forces its original coefficient above `4/3`. Thus the same total credit
also certifies all completed guards. Exhausted credit, an unchanged
maximum budget, a finite precision cap, or a reached visit cut are
handled separately; no next-state guard is inferred from an unresolved
valuation.

The first review clarification concerned no-progress termination. An
unchanged maximum budget after a zero-visit refinement forces a halt
when the maximal allowed budget was used; it need not do so after an
arbitrary submaximal refinement. The final note and fragment explicitly
state the maximal-budget qualification. The driver uses that maximal
choice, truncated only by its declared precision cap.

## Base checkpoint and shortcut-time distinction

The second review clarification separated the two clocks of the base
example. The first odd checkpoint below `N` is index 216, with
`S_216=435`; its shortcut time from `H_r=2z` is therefore 436.
The exact recorded state satisfies

    2*y_216 < N < 4*y_216.

Thus the first shortcut descent occurs at time 435, one step before
that odd checkpoint. The final driver independently replays the shortcut
map from `2z`, verifies the first crossing and its preceding state, and
records the two times under separate field names. The final note and
fragment use the same precise wording. No historical original-origin
clock or frozen record was changed by this clarification.

The carry convention is unaffected: `e_216-e_17` includes contributions
only through checkpoint 215. The contribution at 216 belongs to the
next carry increment. The base exact-credit certificate stops much
earlier, after checkpoint 119, with `e_120-e_17<2^(-37)`; no later
carry is included in that certificate.

## Driver and report scope

The driver compares nested source residues with an independent ordinary
integer oracle, checks the exact lifting counts and minimal terminal-bit
precision, and exercises sharp refinement words. The crossing resolver
actually queries its declared cap, including a non-power-of-two cap;
the unresolved branch is reported explicitly.

The exact-credit comparisons use rational arithmetic and an integer
logarithm. The driver documents the required equality of its supplied
initial budget with `U_p-51`; the actual base certificate supplies that
equality. Its computed stages, guard bounds, and termination are checked
against an independent base trajectory. Nonbase cases remain fixed,
modest-precision source residues and are not represented as evaluations
of the moving-barrier stop.

The report fragment faithfully transcribes the uniform bounds, strict
constants, original entry scale, overshoot qualification, exact-credit
rule, and actual base scope. No rendered PDF inspection is claimed in
this review record.
