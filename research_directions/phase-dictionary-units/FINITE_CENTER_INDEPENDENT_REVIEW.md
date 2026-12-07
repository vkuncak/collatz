# Independent review of the finite-center escape argument

**PASS.** Reviewed `FINITE_CENTER_ESCAPE.md` with SHA-256
`f3ff8286cc8632915d7fdfea165936cd8554ae3e8106e1abb205a845b9deca99`.
This is an ordinary mathematical review of the stated reduction and
corollaries, not a proof-assistant or external-peer-review claim.

## Main reduction

The cleared equation

    3d'Z + du'2^a - d2^a Z' = d'(3u-d)

is correct. It keeps all center-denominator primes in fixed coefficients.
For fixed S containing 2, the variable group
`U_S x <2> x U_S` has rank `2|S|+1`; imposing actual integrality only
restricts its solution set. Each fixed-center pair and variable triple
determines the actual source, valuation, and endpoint uniquely.

The vanishing-subsum classification is complete. The first two positive
terms cannot cancel. The second and third can cancel only if the actual
endpoint is zero, excluded by positivity. Cancellation of the first and
third is exactly `2^a c'=3c-1`. No singleton vanishes, and the full sum is
the positive nonzero right side. The supplied ESS dimension-three bound
therefore applies to all and only the nonzero-defect actual solutions
after the indicated restrictions. The primary theorem and its numerical
bound were separately checked by the root; this review checks their
application, rank, and hypotheses.

## Phase graph and precision

Odd dyadic centers make the zero-edge valuation uniquely
`a=v2(3c-1)`, so the graph has outdegree at most one. The relation

    2^a d Z'=3d'Z

subtracts exactly a from `v2(Z)`, even when d and d' differ, because both
are odd. All actual shifted numerators are positive even integers; the
terminal lower bound is therefore one. The source cannot follow an
infinite zero-edge path. The negative rational anchor itself has zero
shifted value and is outside the positive-source hypotheses.

Finiteness counts distinct transitions, not traversal times. The proof
uses nonrepeating actual states exactly where needed to remove the
finite exceptional transitions. The simultaneous rough-state subsequence
is a limsup statement; the note does not assert an every-state limit or
positive density.

## Source-height bound

Independently derived the sharp recursion. For
`H=log2(U(y0+1))`, `kappa=log2(3)`, a zero run beginning at index i has
at most `H+(kappa-1)i-1` edges. Adding one nonzero edge starts the next
run by `kappa i+H`. The last run yields

    n+1 <= H (kappa^(q+1)-1)/(kappa-1).

The separate integer recursion using
`H_int=floorlog2(U(y0+1))` gives

    n+1 <= H_int (2^(q+1)-1).

The real H is correctly not replaced by its floor in the sharper bound.
Both budgets work for any finite actual labelled prefix; distinctness
is needed only when replacing q by the finite exceptional-solution count.
At most two edges meet each uncovered state, so `q<=E+2v_n` is valid
and gives the stated logarithmic lower bound after inversion.

The independent driver `verify_reset_budget.py` passed 906,020 exact
integer/Fraction assertions. It examined 12,800 source prefixes with
labels chosen to minimize q; small cases additionally enumerated every
label sequence. It covered an odd-denominator rational anchor cycle,
the original `(1,2)^k` family, the explicit resonant reset family, and
J71's failure of odd-integer admissibility. Assertion counts overlap and
are not a count of distinct tested sources. Its receipt SHA-256 is
`b25a2cab07f758c9a136cafe3bc56f988a847e986fcaf5e9af2020799c214a0f`.

## Residual corollary and limitations

The bound `z+1 <= (3^(L+2)+93)/64` uses only `b>=0` and
`c_r<=29`; its subsequent logarithmic bound holds for `L>=3`.
The coefficient comparison `17/8>log2(3)` is correct. If the original
target exceeds the largest exceptional starting value, any surviving
fully covered objective prefix would consist of zero edges and violate
the source-height budget for sufficiently large L.

The largest exceptional source is not bounded by the ESS solution
count alone. The note retains that non-effective threshold and clearly
states the missing coverage hypothesis. It also retains fixed center
and prime sets, actual source admissibility, and the separate cycle
case. No correction is required to the reviewed version.
