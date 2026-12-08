# Primary review of the approximation direction

Reviewed 7 December 2026 against main `e052e090202fe574bff31b10838dfa46971a454c`.

**PASS for the stated ordinary mathematical and finite claims.**

The primary reviewer derived the reduced denominator from the full affine
source identity and independently checked the cross-determinant formula,
including a negative displayed exponent of three. The ternary inequality
uses integrality of that determinant; the binary inequality is the ordinary
height bound. Neither is asserted to be a new independent estimate on an
already actual transition.

For the two-parameter family, the congruence h=1 modulo 18 gives an odd
integer source and an incoming cofactor prime to six. Direct odd-step
substitution gives the first valuation 1 and the stated number of (1,2)
pairs. Every shortcut state in the retained prefix stays above the original
source. The fixed rational values 1 and 11/3, determinant 8, source precision,
and shifted cofactor formulas agree. The exact exit valuation is allowed
to vary with h. Fixed prime support is asserted only after the reset.

The intrinsic identity 2^E C=P+zD is exact and retains all denominator and
source-size costs. It includes the case v3(Z)>=i. The common-cofactor gcd
restriction does not imply monotonic cofactor growth. The two-parameter
family is not asserted to have the residual source shape.

The integrated approximation checker was replayed: 340,660 overlapping
assertions passed. The shared benchmark builder had already passed 5,599
assertions, and the independently implemented comparison was replayed
after integration: 6,930 checks passed. Its separate frozen-control audit
has 11,490 checks. These counts do not count distinct mathematical cases
and are not evidence for an infinite conclusion beyond the supplied proofs.

All earlier research sources and theorem statements remain unchanged.
The second direction will add the combined report after this source
component is frozen. No historical Lean suite, deep unit theorem, or
published tree-counting computation was replayed here.
