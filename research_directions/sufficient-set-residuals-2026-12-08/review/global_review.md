# Independent combined review of the sufficient-set residual checkpoint

Date: 8 December 2026. Reviewer: `global_bridge`. Accepted with the
stated hypotheses. This review is independent of both authored
mathematical components. It is internal proof review and exact finite
verification, not external peer review or formal verification.

## Proof and scope audit

The direct-ancestor barrier is valid for `N>=3`, a positive source
`x=20 mod3^N`, a final member of S, and at most `N-3` odd inversions.
Its evaluation at 20 uses the divisibility margin of three ternary
digits, the final-integrality lemma, and positivity. The nonpositive
affine offset then forces a slope at least one. There is no hidden
even-step bound. The finite-list corollary correctly increases N to
at least 12 before intersecting the residual cylinders. Its scope is
direct ancestors, not general two-arm mergers; the displayed actual
two-arm family confirms that distinction and is outside the repeated
return cylinder.

The 19-step inverse prefix, unbounded odd run, and exact unit test
give positive actual paths on whole parameter progressions. Their
orientation is from the smaller constructed source forward to the
original input. The size argument retains the full negative offset;
the sufficient boundary `r>=9` is supported by an actual wrong-size
case at `r=8`. Distinct run classes have different exact valuations.
The CRT intersection supplies actual initial repetitions separately
from the ancestor path. Expressing the rule from the later endpoint
first undoes those repetitions and does not create an extra size gain.

The dynamics bounds retain `x>=20`, the additive offset of repeated
returns, and the exact 52-step integer comparison. The correction
length is selected from eighteen consecutive exponents beginning at
four, so it handles both the residue and the six-step worst-case size
bound. The full binary word and the ternary source condition jointly
give a nonempty actual progression. Every displayed descent is below
the original source. Only one of the `2^k` refinements of each exit
is covered. Their finite relative-density formula and its shrinkage
are not interpreted as the frequency of all successful trajectories.

The necessary remaining-word bound starts at time `6h` and permits
arbitrary positive smaller sources on the other arm. Its strict
inequality and integer rounding are correct, including `h=1,2`.
It does not constrain a merger at an earlier point of the initial
expanding stretch. The fixed eighteen-zero failure is an actual
whole-cylinder failure at `h=53`, not a formal-word example.

The common progression `x=20 mod3^13` with actual word
`(111100)^h0000011` is nonempty by CRT. Its parameter has ternary
valuation zero in the new inverse test. Its exact five even steps
followed by two odd steps exclude both imposed even-run rules.
For `h>=15`, the exact comparison `3^60>2^95` puts the repeated
endpoint above `32x`; each of the five halvings and both following
odd steps stays above x. The complete repeated blocks also stay
above their own starts. Thus the whole finite prefix is above the
original source, without any claim about eventual descent or other
mergers. An independent `h=14` boundary control actually descends
at the fifth halving, so exclusion by the rules alone is not used as
a substitute for that size argument.

## Root synthesis

README, provenance, next-task instructions and the wrapper fragment
retain these distinctions and the unproved universal merger premise.
One wording issue was resolved before binding: the README now
imposes `x=20 mod3^N`, `N>=3`, jointly with the actual binary prefix
before claiming that the forward endpoint belongs to S. Compatibility
of two separate congruences would not by itself impose that source
hypothesis. No other mathematical correction remains.

The previous literature audit is inherited and is not described as a
fresh inspection. The common remainder is not asserted to lack all
certificates. These are new reductions on specified families, not a
proof of Collatz or complete coverage of an exit pattern.

## Targeted independent controls and bindings

`global_review.py` uses one-bit lifting through the actual shortcut
map to reconstruct its source cylinders independently of the authored
affine-cylinder routines. It verifies selected full forward polynomial
trajectories for the variable-run ancestor and post-exit return rules,
all 63 residue correction choices, the fixed-run 52/53 boundary,
the remaining-word rounding, and common-remainder boundaries at
`h=14,15`. It checks the two-arm scope control and the full negative
offset rather than replaying the authored broad suites.

The independent suite passes **137 exact assertions**; its category
counts and sample data are in `global_controls.json`.
All nine authored receipt bindings are checked
separately. Their primary assertions are not added to the independent
count. The three reviewed fragments have a raw control-byte scan and
resolved, unescaped source paths. `global_review.json` binds the two
complete authored components, all four synthesis files, and these
independent review artifacts. No PDF visual inspection is claimed by
this review driver.
