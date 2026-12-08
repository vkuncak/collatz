# Independent review of the residual inverse family

Date: 8 December 2026.

Status: **accepted with the stated hypotheses**.

This review covers the complete authored proof
`../arithmetic/RESIDUAL_INVERSE_FAMILY.md`, its report fragment,
its exact driver and its final-path validation receipt. It is an
ordinary independent mathematical review with separate exact controls;
it is neither a formal proof replay nor external peer review.

## Mathematical findings

The inverse integrality lemma is valid for a positive integer input.
After the first failed odd inversion, the denominator is a positive
power of three and its reduced numerator remains a unit modulo three
under either operation. Integrality cannot be restored later. On an
integral path, positivity and the reversed forward parities follow
at each step. The positivity hypothesis is retained throughout.

The direct-ancestor lower bound uses the correct domain: `N>=3`,
`x>0`, `x=20 mod3^N`, and at most `N-3` odd inversions, with no
restriction on even inversions. Substituting 20 into the same affine
word preserves final integrality and the residue modulo 27. Its
positive output must be at least the least member 20 of `S`.
The nonpositive affine offset then forces slope at least one, and
the displayed decomposition proves `y>=x`. This also justifies the
finite direct-word-list corollary. It does not apply to arbitrary
two-arm mergers; the explicit two-arm control correctly demonstrates
that distinction and is explicitly outside the repeated-return class.

I independently reconstructed the forward affine word corresponding
to the fixed inverse prefix and to its appended odd runs. The prefix
has length 19, nine odd inversions, and constant 1470946. Its complete
base path at 20 is correct. On the whole source progression it ends
at `27(17+2^19 t)-1`, so the stated exact ternary divisibility supplies
all further odd inversions.

The full inverse family has affine form

\[
y=\frac{2^{19+r}x-(1451263\,2^r+3^{9+r})}{3^{9+r}}.
\]

Its slope is below one at `r=9` and decreases by the exact factor
`2/3`. Its offset is negative; positivity follows separately from
the actual inverse states. Therefore the proof really compares with
the original source and yields `0<y<x`. The unit condition is exactly
same-set membership. The `r=8,t=383` larger-output control is correct
and prevents silently dropping the sufficient size threshold.

The class modulo `3^r` follows directly from imposing the final
forward affine congruence. Its normalized unit is nonzero modulo
three, so the valuation is exactly `r-2` and different values of `r`
give disjoint classes. The stated source and target progression
steps, first `r=9` family, and repeated-return intersection example
are correct. CRT proves an infinite intersection for every prescribed
`h>=1,r>=9`; it does not prove coverage of any entire `R_h`.
The canonical inverse of the expanding stretch first returns to
the original source. It does not itself supply the size gain.

The exact leftover `x=20 mod3^13` has `t=0 mod3`, hence
`17+2^19 t=2 mod3`; it is excluded by this family at every expanding
depth. Exclusion from this particular rule is not a no-merger or
nonconvergence assertion. These limits remain explicit in the report
fragment and the receipt.

## Independent controls and evidence

`verify_arithmetic_review.py` uses a forward-affine construction of
the reversed words, rather than importing the authored inverse
implementation. It checks whole progressions coefficientwise,
including all forward parities and the orientation `T^(19+r)(y)=x`.
It obtains the ternary class from the forward congruence, tests the
lower size boundary, and intersects source congruences directly in
`x` rather than copying the author's parameter CRT calculation.
Separate controls test the integrality invariant, unrestricted even
inversion counts in the lower-bound argument, and the two-arm scope.

The independent assertion count is recorded in `arithmetic_controls.json`.
The canonical authored receipt records 1,266 primary assertions; it
was inspected and its bindings checked, not replayed or included in
the independent count. The final review receipt binds the reviewed
inputs and these independent review artifacts. No broad historical
test suite or uniform claim is inferred from finite checking.

No mathematical correction was requested. Complete smaller-`S`
coverage, including the explicit remaining inputs, is still open.
