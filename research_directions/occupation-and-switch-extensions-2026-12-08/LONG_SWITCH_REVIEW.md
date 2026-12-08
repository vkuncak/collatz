# Independent internal review of the long-switch exclusion

Date: 8 December 2026.

## Finding

The sharp maximum, effective growing-slot exclusion, and two-sided
asymptotic threshold in `LONG_SWITCH_EXCLUSION.md` are correct with the
stated hypotheses. This is a new exclusion of an entire specified formal
family in the original critical central band. It is stronger than checking
the base gap of one interpolated example, and it permits every remaining
positive valuation word and every compatible suffix.

The conclusion is conditional on membership in the initial pair language.
The note correctly leaves exhaustive coverage, other endpoint bands,
other totals, and actual crossing existence unresolved. A forced exit
from the pair language is not a descent certificate.

This is internal assistant review, not external peer review or formal
verification.

## 1. Sharpness and the essential trailing-step condition

The family has the actual retained prefix, `q` slots in
`{(1,2),(2,1)}`, and `ell=m-2q>=1` remaining positive valuations at the
critical total `s=U_n`. The prefix slack `U_p-t>=1`, one-step barrier
increments at least one, and two-step increments at least three make
both choices feasible in every slot. The pair endpoint remains strictly
below its barrier, so the subsequent upper profile `S_i=U_i` joins it
with positive increments.

At each odd slot position, `(2,1)` gives the larger cumulative sum;
all pair boundaries are unchanged. The ordered numerator is increasing
in each cumulative sum. Therefore all `(2,1)` slots followed by the
upper barrier profile simultaneously attain the maximum over all patterns
and all remaining words.

The contribution from the slots is `7 Lambda(1-rho)`. Since at least
one valuation remains, the fixed boundary term contributes
`Lambda*rho/3`. The other free coordinates give the rotation tail sum.
This yields exactly

\[
C_q=7\Lambda-\frac{20}{3}\Lambda\rho
       +\frac\Gamma3H_{\rm tail}.
\]

The separate boundary term is why `ell>=1` cannot be dropped. The
fixed-pattern correction also has the correct factor `2 Lambda/9`,
and summing it bounds the difference between any pattern's maximum
and the global maximum by `2 Lambda(1-rho)<1/6`.

Attainment is formal: it does not assert the full prescribed-source
congruence. Fixing a suffix gives a subset of the family, so the same
quantity remains an upper bound without an assertion of attainment
for that particular suffix.

## 2. Exact endpoint transfer and strict integer rounding

I independently normalized the inequality `C_q<B_-`. The exact condition is

\[
H_{\rm pre}-\frac23H
 >\frac{62}{3}-\frac2\Gamma+
       \frac{56/3-20\rho}{\Gamma_p}.
\]

The right side is strictly less than 20 under `1<Gamma<2`,
`Gamma_p>56`, and `rho>0`. The stronger coefficient bound on the
certified progression is valid: `3^181>3*2^270` implies
`3^181/2^221>2^50>56`.

Splitting the rotation sum into its disjoint prefix and tail preserves
the shared terms and gives

\[
H_{\rm pre}-\frac23H
\ge\frac23[(\alpha+2\beta)q-\beta(m-1)]-\frac35.
\]

With `alpha+2 beta=108477/50000`, the proposed integer ceiling makes
this lower bound at least 20. The desired inequality remains strict
because the opposing bound is strictly less than 20. Thus equality
in the ceiling condition introduces no missing boundary case.

The declared cut comparison is also sound. The sufficient affine
threshold is `13262519/34703<383`, after accounting for both the
ceiling and the `floor(3m/4)` remainder. All nonbase progression
members have `m>=3084`. The note separately treats the base `m=330`,
where the uniform sufficient slot count 125 extends beyond the
declared 247 post-prefix positions.

## 3. Uniform rotation averages and both sides of the threshold

The proof of phase-uniform averages is complete. Nonzero Fourier modes
have uniform geometric-series bounds because the rotation is irrational.
The Fejer-kernel argument gives uniform approximation for continuous
periodic functions. Continuous upper and lower envelopes of the single
jump of `f(v)=2^{-{v}}` have integrals approaching the integral of `f`,
so they extend the phase-uniform conclusion to this discontinuous function.
The minorant's identified endpoint is correctly assigned the left-limit
value `1/2`; the value of the original periodic function there remains one.

The extension from long averages to an error `o(m)` uniformly over all
partial lengths `0<=h<=m` follows by separating finitely many short
lengths from the uniform large-length bound. This justifies uniformity
over the permitted slot counts, including tails of varying length.

Consequently

\[
C_q-B_-=(2\Gamma\mu/9)(m-3q)+o(m)
\]

has the claimed uniform sign away from `q=m/3`. Above the threshold,
the maximum of the entire family is excluded. Below it, the positive
linear margin persists after the bounded fixed-pattern correction.

For the below-threshold construction, choosing the least eligible odd
integer **at or above** the real band bottom gives a gap less than four.
The common chosen integer lies in the band for sufficiently large `m`.
Every pattern's minimum is below one, while the lower band edge exceeds
one. Thus every pattern brackets that same integer. Lowering the free
coordinates in increasing order preserves positivity, the slots, the
critical total, and every barrier; each step is strictly smaller than
`Gamma/6`. The near-completion claim follows without introducing actualness
or exact endpoint equality.

This proves formal sharpness at the one-third scale. It supplies no
numerical asymptotic cutoff, no claim in the transition region
`q=m/3+o(m)`, and no actual survivor below that threshold.

## 4. Computations actually performed

I replayed `verify_long_switch.py` without overwriting its receipt.
All **9,461 assertions** passed: 48 slot families, 176 fixed-pattern
classes, 6,614 compositions enumerated with 4,522 feasible, and 828
coordinate interpolation steps. Its formal `r=4,q=120` control preserves
the barriers but matches only 55 source bits and fails the full source
filter.

I also ran a separate exact checker with independently summed full
ordered numerators and a nonempty fixed prefix. It checked:

- 36 global slot families and 120 fixed-pattern classes, covering
  1,048 feasible completions; every predicted attained maximum agreed
  with direct enumeration.
- All 164 permitted slot lengths at `r=4`. The maxima decrease strictly.
  The first exclusion of every eligible integer endpoint occurs at
  `q=123`; the first exclusion of the whole real central band occurs
  at `q=124`; the uniform explicit bound gives `q_*(330)=125`.

The last sweep is an additional finite review control. These three
thresholds concern different statements and must not be conflated.
The discrete exclusion at 123 fits within the base cut; the uniform
certificate at 125 does not. The actual base source's previously
verified infeasibility at odd index 216 is a separate fact.

The checked final hashes agree with `long_switch_receipt.json`:

- Proof SHA-256:
  `bb906aeb0844c9c05b93a4b5f3a66daa1e119d80c9abbb47a48e133fd24479d1`.
- Driver SHA-256:
  `5eb9f9c2ff70c2a7c58477ea5ba74d8da9c578ff887e7311b9d6a8a2e5eddfe1`.

The finite controls support the formulas and implementation. The
uniform exclusion and asymptotic sharpness follow from the written
proofs. No historical research suite or Lean proof was replayed.
