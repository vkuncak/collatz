# Independent review: fixed forms and periodic-center products

**Verdict: passed. No mathematical correction is required in the reviewed
claims.** This is an internal ordinary-proof review, not formal verification
or external peer review. No literature-priority claim is assessed or made.

## Reviewed draft paths and scope

Primary mathematical draft:

- `series/ARITHMETIC_APPROXIMATION_EXTENSIONS.md`

Related component files consulted:

- `series/chronological_approximants.tex`
- `series/positive_center_units.tex`
- `series/REVIEW_SHIFTED_STATE_S_UNITS.md`

The focused review covers the raw fixed-form obstruction, reduced-height
and local-product calculations for a fixed periodic center, periodic-word
agreement and plateaux, the stated algebraic-target interface, and the
elementary nondegeneracy and group-rank calculation for positive centers.
It is not a new audit of the external Subspace Theorem or unit-equation
theorem: their primary-source normalization audits are separate component
dependencies. It is also not a rendered-layout review of the series report
or a full review of the separate Padé component.

No additional computation was needed for this proof review, and no
production file was edited.

## 1. The raw fixed-form obstruction

The setup retains an actual nonrepeating positive odd Syracuse orbit,
with

    Q_n=A_n/3^n,  m_n=2^S_n/3^n,
    m_n y_n=y_0+Q_n,
    E_n=alpha-Q_n,  T_n=E_n/m_n.

The positive tail formula gives `T_n>=1`. Equality requires every future
valuation to equal one. This is impossible for a positive odd integer,
because each such transition reduces `v_2(y+1)` by one. Thus `T_n>1`;
at `n=0` this also gives `alpha>1`.

For each fixed pair of independent linear forms, I checked the local
lower bounds separately:

- At infinity, at most one form vanishes on the limiting direction
  `(alpha,1)`. Its value has scale `3^n E_n`; a nonvanishing form has
  scale `3^n`. The pair is therefore bounded below by a positive constant
  times `3^(2n) E_n`, including the case where neither form vanishes.
- At two, at most one form vanishes on `(-y_0,1)`. Its exact error scale
  is `2^(-S_n)`; the other form is eventually bounded away from zero.
- At three, `A_n` is a unit. A form with nonzero `A` coefficient has
  eventually constant nonzero absolute value; a form proportional to
  the second coordinate contributes the factor `3^(-n)`. Independence
  excludes two forms of the latter kind.

Their product is bounded below by a fixed positive multiple of

    3^n E_n 2^(-S_n)=T_n>1.

The natural six forms attain this scale exactly. The vector `(A_n,3^n)`
is primitive, and its ordinary height is comparable to `3^n`, so the
normalized lower bound has the claimed height exponent. The proposition
does not rule out moving forms, additional primes supplying new
divisibility, higher-dimensional coordinates, or different approximants.
Fixed coefficient rescaling changes only the constant.

## 2. Periodic centers and exact reduced denominators

For a block `V` with total `s` and length `ell`, the center

    c=C_V/(3^ell-2^s)=u/d

has a nonzero denominator. In reduced form its numerator and denominator
are odd and prime to three; `d` is positive while `u` may have either
sign. Its reference fixed seed is `-c`. The positive real periodic sum
interpretation is asserted only when `2^s<3^ell`.

For the changed approximants

    R_n(c)=Q_n+c m_n=(dA_n+u2^S_n)/(d3^n),

the two error identities are correct:

    alpha-R_n=m_n(T_n-c),
    R_n+y_0=m_n(y_n+c).

For fixed `c`, both the real and dyadic convergence claims follow from
the established limits and `m_n->0` in the respective senses. Writing

    e_n=v_2(dy_n+u),  v_n=v_3(dy_n+u),
    tau_n=min(n,v_n),  N_n=dA_n+u2^S_n,

the exact dyadic error is `2^(-S_n-e_n)`. Since `d` is odd and
`gcd(u,d)=1`, one has `gcd(N_n,d)=1`. The identity

    N_n+d y_0 3^n=2^S_n(dy_n+u)

then gives

    gcd(N_n,d3^n)=3^tau_n,
    D_n=d3^(n-tau_n),  P_n=N_n/3^tau_n.

The reduced-height statement follows because `R_n` has a finite positive
real limit. The proof that `n-tau_n->infinity` is sound: a bounded-height
subsequence would contain a repeated rational value, which would have to
equal both the positive real limit `alpha` and the negative rational
dyadic limit `-y_0`. Consequently `v_n<n` eventually for a fixed center.
The eventual qualifications also ensure `dy_n+u>0` and avoid its possible
single zero when the center is negative.

## 3. Agreement, repeated blocks, and local products

For an actual copy of `V`, the identities

    y_(n+ell)+c=(3^ell/2^s)(y_n+c),
    R_(n+ell)(c)=R_n(c),
    e_(n+ell)=e_n-s,  v_(n+ell)=v_n+ell

are correct. The criterion for `k` full copies is
`e_n>=ks+1`: the additional bit is precisely the terminal oddness bit.
Thus a repeated run preserves one rational approximant and does not
automatically supply many distinct improving approximants. The all-one
case has exactly `v_2(y_n+1)-1` successive valuation-one transitions,
matching the plateau endpoint used in the draft.

At the primitive vector `(P_n,D_n)` and for sufficiently large `n`, the
complete local factors are:

    infinity: D_n^2 |alpha-R_n|,
    2:        2^(-S_n-e_n),
    3:        3^(-(n-v_n)),
    p | d:   product 1/d.

Therefore the displayed fixed-place product is exactly

    P_n(c)=D_n |alpha-R_n| 2^(-S_n-e_n)
          =d 3^(-v_n) 2^(-e_n) |T_n-c|
          =h_n |alpha-R_n|/(y_0+R_n),

where `h_n=(dy_n+u)/(2^e_n3^v_n)` is positive and prime to six.
If only the three natural places are included, the product is `d` times
this quantity, yielding the stated `d^2` coefficient. No fixed-denominator
local factor has been dropped.

For a moving center, its denominator cannot be absorbed by adjoining an
uncontrolled moving set of places. The formula requiring `v_n<n` also
cannot silently be used at `v_n>=n`, where the ternary numerator factor
must be retained. Both limitations are stated in the draft.

## 4. Conditional Diophantine consequence and positive-center extension

The algebraic-target conclusion uses fixed places, fixed independent
forms, and primitive vectors. Under the cited Subspace Theorem, finitely
many rational lines result. A fixed rational ratio cannot recur infinitely
often because of the incompatible real and dyadic limits above. This
justifies the eventual inequality, including the handling of rational
`alpha` and its finitely many possible zero errors. The conclusion is
conditional on algebraicity; demonstrating a small product without that
additional input would establish transcendence rather than eliminate the
orbit.

For `c=u/d>1`, the transformed transition

    3z+u2^a-2^a z'=3u-d,
    z=dy+u,  z'=dy'+u,

is exact. In the normalized unit equation, the first evaluated term is
strictly greater than one. The only other possible two-term cancellation
would require `2^a=3-d/u`, which lies strictly between two and three.
Thus every counted transition is nondegenerate. The product group has
rank `2|S|+1`, giving the stated exponent `18^9(2|S|+2)` under the
cited theorem. Distinct nonrepeating states give distinct transitions.

The resulting large-prime assertion concerns successive pairs. The
lower-density-one-half consequence follows because every sufficiently
late adjacent pair contains an index with a prime factor beyond the fixed
bound. It gives neither an individual cofactor growth rate nor a result
for centers chosen anew at each index. These qualifications are preserved.

## Overall assessment

The raw obstruction and the changed-approximant product are consistent:
the latter changes the rational point and is therefore outside the former
fixed-coordinate obstruction. The formulas identify an additional
source-arithmetic target without claiming that its required real-error
and cofactor estimates have been proved. Nothing reviewed here establishes
Collatz convergence, excludes divergent orbits, or proves algebraicity
of the real chronological limit.
