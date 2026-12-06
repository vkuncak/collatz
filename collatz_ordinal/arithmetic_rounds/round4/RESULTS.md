# Round 4: uniform logarithmic growth and exact coupled precision

This round transfers the fixed-deficit information to a varying deficit
and retains the higher-order ternary corrections.

For every smaller two-phase source at the second residual checkpoint,
uniformly over K, the first even length satisfies

    log(b) > sqrt(1 + r/10^15) - 1.

The proof applies the original Yu theorem to the varying rational unit
`1-4*(3/2)^K`, includes its height explicitly, and uses the exponent-one
refinement of the theorem. The existing valuation of b then eliminates
K. Every polynomial upper bound `b<=A*r^d` is therefore eventually
excluded, with an exact integer cutoff algorithm for each A,d. This
does not exclude b on the exponential scale allowed by the source
bound. See `uniform_yu/UNIFORM_YU.md`.

The necessary ternary congruence is also exactly represented by a
quadratic polynomial in 3^r with fixed 3-adic coefficients for each K.
Its omitted remainder has exact valuation K+3r+1, beyond the preliminary
required precision. That preliminary filter must not be confused with
the full inverse valuation of a surviving candidate. A relation between
the constant centers proves that K=1 and K=3 cannot both support smaller
sources at the same r. Combined with the K=2 exclusion, at most r-2
deficits can succeed at any r>=3. See
`three_adic_precision/NOTE.md`.

## Review and checks

The root reviewed both proofs. The approximation researcher independently
checked the original Yu source and the uniform height transfer; the
polynomial researcher independently checked the quadratic coefficient
valuations and signed incompatibility argument. Exact controls include
136 independently generated congruence/shadow instances, five polynomial
cutoff certificates, 146 quadratic controls, and 64 center-coupling
controls. The code never assumes that a generated congruence is a smaller
source. These remain ordinary proofs with finite implementation checks,
not new Lean results.

## Decision for Round 5

Study the boundary bands K=r-j, where the source slope leaves only
finitely many even-length cofactors for each fixed j. Derive their
uniform parameter sieves and approximation requirement. Audit whether
an additive logarithm theorem actually applies to that requirement,
including the precision lost by dropping moving corrections.
