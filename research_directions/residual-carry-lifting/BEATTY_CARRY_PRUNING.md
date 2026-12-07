# A deterministic pruning of the guarded residual carry window

## Status and scope

This note proves a smaller upper carry window for the actual residual source.
It does **not** exclude every permitted carry, prove the `4L` balance target,
or prove residual descent for all indices. The new bound removes one quarter
of the previous asymptotic upper width near coefficient crossing. An exact
fixed-total bound is sharper still.

The inputs already established in the repository are the exact source filter,
the initial residual checkpoint, and the first-coefficient-crossing bound

    tau(K) < 2^14 K^15 / 3.

The contribution here is their combination with the *integer* prefix-division
barrier, followed by a twelve-term arithmetic estimate for its rounding
factors. This is a finite, deterministic use of the particular residual
coefficient history; it does not transfer an ensemble distribution to the
prescribed source. No literature-priority claim is made for the underlying
coefficient-barrier or rotation mechanisms.

Baseline sources, all at repository HEAD
`414e3d2091256d04c2d472742b7e3b8c0ae123d6`:

- `research_directions/source-height-gap/SMALL_TAIL_AND_CARRY.md`, section 5.
- `research_directions/first-passage-offsets/SOURCE_FILTER.md`.
- `research_report/sections/actual_parity.tex`, initial checkpoint theorem.
- `research_report/sections/arithmetic_approximation.tex`, first-crossing
  theorem and its polynomial threshold.

## 1. The exact source and the original target remain fixed

Let

    r >= 4,                  L = 2*3^r + 1,
    N = 2^L - 1,             c = 29 (r odd), 13 (r even),
    H = (3^(L+2)+c)/64,       b = v_2(H),       z = H/2^b.

The known actual prefix from `N` to `H` has `L+6` shortcut steps and
`L+2` odd inputs. Normalizing `H` to the odd source `z` adds `b` even
steps. Set

    T0 = L+6+b,              kappa = log_2(3).

For a positive composition `a=(a_1,...,a_n)` of `s`, write

    S_i = a_1+...+a_i,       S_0 = 0,
    B_n = sum_(i=0)^(n-1) 3^(n-1-i) 2^S_i,
    F_n = B_n/2^s,          lambda = 3^n/2^s.

Throughout the useful range is

    1 <= n <= 3L-2.                                             (1)

It includes `n=floor(17L/8)`. The source filter is retained in its full,
extra-bit form:

    B_n = 2^s - 3^n z  (mod 2^(s+1)).                           (2)

This condition is equivalent to every valuation in `a` being exact from
the prescribed positive odd source `z`. Equivalently,

    2^(b+6) B_n = 2^(s+b+6) - 3^(L+n+2) - c3^n
                    (mod 2^(s+b+7)).                          (3)

The original target is always `N`, not `z` or a censored restart.
If `z<N`, normalization has already descended and there is no surviving
candidate. Otherwise an actual surviving word has every checkpoint
`z=y_0,y_1,...,y_n >= N`. Since the intermediate even divisions in each
Syracuse block decrease to its terminal odd checkpoint, these are exactly
the no-descent guards on every intermediate shortcut state as well.

## 2. In this budget, survival is exactly the integer coefficient barrier

Define the cumulative coefficient relative to the *original* source `N` by

    Gamma_i = 3^(L+i+2) / 2^(T0+S_i),       0 <= i <= n,
    U_i = floor((L+i+2) kappa) - T0.                            (4)

### Lemma 1: no offset exception occurs in the stated budget

For every `L>=163`,

    N > 2^44 L^15 / 3.                                        (5)

Consequently every actual first coefficient crossing with at most `4L`
odd inputs is an actual descent below `N`.

**Proof.** The base comparison is the exact integer inequality

    3(2^163-1) > 2^44 * 163^15.

The ratio `(2^(L+1)-1)/(2^L-1)` is greater than two. Also
`((L+1)/L)^15 <= (164/163)^15 < 2` for `L>=163`; the last comparison
is again an integer-power inequality. This propagates (5).
For an odd count `K<=4L`, the established threshold gives

    tau(K) < 2^14 (4L)^15/3 = 2^44 L^15/3 < N.

The first-crossing theorem gives the asserted descent. Since `r>=4`
implies `L>=163`, it applies here. No new logarithmic-form estimate is
being asserted.  □

### Lemma 2: exact guarded-source equivalence

Under (1), a composition satisfying (2) survives above `N` through its
last checkpoint if and only if

    Gamma_0 > 1,       S_i <= U_i  for every 1 <= i <= n.        (6)

Equivalently, all the original-target guards may be kept as the exact
integer comparisons

    2^(T0+S_i) < 3^(L+i+2),       0 <= i <= n.                  (7)

**Proof.** If an actual surviving trajectory had a coefficient crossing,
its first such crossing would have at most `L+n+2<=4L` odd inputs.
Lemma 1 would give an actual descent, a contradiction. Hence every
coefficient is at least one. Equality is impossible between the positive
power of three and the power of two in (7), so the inequality is strict.
Taking the integer floor gives (6).

Conversely, the known initial word has not crossed. A normalization
segment contains only even steps, and its coefficient decreases to
`Gamma_0`. In each subsequent Syracuse block the first shortcut step
multiplies the coefficient by `3/2`, and its remaining even steps decrease
it to `Gamma_i`. Thus (6) keeps every intermediate coefficient above one.
Every prefix affine offset from `N` is nonnegative, so every actual state
is at least `N`. Condition (2) supplies all the intermediate actual
integrality and parity guards.  □

The condition at `i=0` matters. If normalization has already crossed, the
candidate is excluded before the tail word is considered. One may screen
this either by `z<N` or by `Gamma_0<1`; for `r>=4` they are equivalent
under the known initial word, by the same lemma.

For the fixed objective `n=floor(17L/8)`, set `K=L+n+2`. A surviving
deficient total `s=4L-b-d` must obey the explicit integer restriction

    d >= d_min(r) := 5L+6-floor(K kappa).                       (8)

The normalization exponent `b` cancels. Thus every total with
`1<=d<d_min(r)` is already excluded. This exact cutoff is a consequence
of the existing first-crossing theorem, not a new proof that the actual
word reaches it.

## 3. A sharp formal upper offset at a fixed total

Assume `Gamma_0>1`, `n<=s<=U_n`. Put, for `1<=i<=n`,

    V_i = min(U_i, s-n+i),

and define the exact rational number

    M_(r,n,s) = 2^(-s) [3^(n-1)
                    + sum_(i=1)^(n-1) 3^(n-1-i) 2^V_i].      (9)

### Proposition 3: fixed-total upper bound

Every exact-source surviving word of total `s` satisfies

    F_n <= M_(r,n,s).                                         (10)

Moreover (9) is the exact maximum over **formal positive compositions**
of `s` satisfying the barrier (6). It need not be attained by the
prescribed-source word.

**Proof.** Each `S_i<=U_i` by Lemma 2. Positivity of the remaining
`n-i` parts also gives `S_i<=s-n+i`. Every summand defining `B_n`
is increasing in its own `S_i`, proving (10).

For sharpness in the stated formal class, take `S_0=0` and `S_i=V_i`.
The increments of `U_i` are one or two because `1<kappa<2`. Both
`U_i` and `s-n+i` have increments at least one, so their minimum does
as well. Since `U_0>=0`, each `U_i>=i`; also `s-n+i>=i`. Thus
`V_1>=1`, all subsequent increments are positive, and `V_n=s`.
The resulting composition is feasible and attains every upper summand.
Its source congruence (2) has not been asserted.  □

This provides an exact computable carry exclusion, with no real-logarithm
rounding in its implementation: compute `floor(log_2(3^k))` as
`bitlength(3^k)-1`.

## 4. A uniform twelve-step improvement

Let

    Gamma = Gamma_n,
    eta = 2^T0 / 3^(L+2) = 1/Gamma_0,       0<eta<1,
    f(x) = 2^(-{x}),

where `{x}` is the fractional part. Dropping only the terminal-total
part of the minimum in (9) gives

    F_n <= (Gamma/3)
          [eta + sum_(i=1)^(n-1) f((L+i+2) kappa)].            (11)

The first term uses the *known initial residual word*: `S_0=0`, rather
than replacing it by the much larger allowed barrier `U_0`.

### Lemma 4: an exact rotation estimate

For every real `x`,

    sum_(j=0)^11 f(x+j kappa)
        <= 2349463/262144 < 9.                               (12)

**Proof.** Between the twelve points `x={-t kappa}`, `0<=t<=11`,
each summand decreases exponentially, and its only discontinuity is an
upward jump to one. Therefore a maximum occurs at one of those points.
The value there is

    W_t = sum_(j=0)^11 f((j-t) kappa).

The exact floor list for `u=0,...,12` is

    floor(u kappa) = (0,1,3,4,6,7,9,11,12,14,15,17,19).

It follows directly from the integer comparisons `2^k<3^u<2^(k+1)`
(with equality at `u=0` handled separately). In particular,

    floor(u kappa)+floor((12-u) kappa)=18,  1<=u<=11.

Thus, for `u=t+1`,

    W_(t+1)-W_t = f(-u kappa)-f((12-u) kappa)>0,

because the ratio of the first term to the second is
`3^12/2^19=531441/524288>1`. Hence the maximum is `W_11`, and

    W_11 = 1 + sum_(u=1)^11 3^u/2^ceil(u kappa)
         = 2349463/262144
         = 9 - 9833/262144.

Every number in this calculation is rational and exactly checkable.  □

For the remainder block one can use its own exact maximum. Set

    M_t = max_x sum_(j=0)^(t-1) f(x+j kappa),     M_0=0.

The same breakpoint calculation gives, in order `t=0,...,11`,

    M_t = 0, 1, 7/4, 23/9, 119/36, 319/81,
          1213/256, 5581/1024, 14501/2304, 64565/9216,
          159181/20736, 695773/82944.

Each entry is the maximum of its `t` explicitly rational breakpoint
values. In particular, exact subtraction in this twelve-entry table gives

    max_(0<=t<=11) [1+M_t-(3/4)(t+1)] = 5/9,                 (12a)

attained at `t=3,4`. This refinement was supplied by the independent
review of the initial twelve-block argument and independently recomputed
by the control driver.

### Theorem 5: the improved guarded carry cap

Write `n-1=12q+t`, `0<=t<=11`, and `M12=2349463/262144`.
Every exact-source surviving word in (1) satisfies

    F_n <= (Gamma/3)(eta+q M12+M_t)
         < Gamma (n/4+5/27).                                (13)

**Proof.** Partition the sum in (11) into consecutive twelve-term blocks
and a remainder of length `t`; apply (12) to the blocks and the exact
maximum `M_t` to the remainder. Since `eta<1` and `M12<9`, (12a) gives

    eta+q M12+M_t < 1+9q+M_t
                       <= (3/4)n+5/9.

This proves (13), including its strict final inequality. The simpler
remainder estimate `M_t<=t` already gives `F_n<Gamma(n/4+1)`.  □

## 5. The resulting integer carries and what has been excluded

Let `Y_*` be the least positive odd integer strictly greater than
`lambda*z`, and set

    delta = Y_*-lambda*z,       0<delta<2.

The exact-source filter says precisely

    F_n = delta+2J,             J an integer >=0.              (14)

Its phase is kept exactly from the residual source:

    lambda*z = (3^(L+n+2)+c3^n)/2^(s+b+6).                    (15)

The fixed-total maximum is at most the block cap, by (11)--(13).
Thus define the exact upper number `C_exact=M_(r,n,s)`; no minimum
with the weaker block cap is needed. The newly permitted carry window is

    0 <= J <= floor((C_exact-delta)/2),                       (16)

with an empty window if the upper bound is negative. The simpler strict
version of (13) is

    J <= ceil((Gamma(n/4+5/27)-delta)/2)-1.                   (17)

The ceiling-minus-one in (17) preserves the strict inequality. Replacing
it by a floor is safe only if one weakens the strict upper cap to a
nonstrict cap or separately handles its integer boundary.

All original-target endpoint guards remain satisfied for a surviving
candidate: Lemma 2 gives `Gamma>1`, and (15) is

    lambda*z = Gamma (N+1)(1+c/3^(L+2)) > N.

Thus the lower endpoint guard on `J` is zero in this surviving range.
Candidates with a coefficient crossing have already been excluded by
Lemma 1, not silently omitted.

For comparison, the previous cap was

    C_old = lambda*z [(1+1/(3N))^n-1].                        (18)

When `n` is proportional to `L`, `Gamma` is bounded above and below by
positive constants, and `r` tends to infinity,

    C_old = Gamma*n/3 * (1+o(1)),
    Gamma(n/4+5/27) = Gamma*n/4 * (1+o(1)).

Consequently the new upper carry count is at most three quarters of the
old count asymptotically: the bounds are `Gamma*n/8+O(1)` versus
`Gamma*n/6+O(1)`. The twelve-block value itself improves the asymptotic
factor from `3/4` to `M12/12`, approximately `0.74687417`.
This is an exclusion of an upper portion of the old window, not an
exclusion of every carry in the reduced window.

For a convenient coefficient-depth parameter `e=U_n-s>=0`, put
`K=L+n+2`. Then

    Gamma = 2^(e+{K kappa}),                                 (19)
    lambda*z = Gamma (N+1)(1+c/3^(L+2)).

Both the coefficient and the terminal carry phase at a fixed depth `e`
are independent of the normalization exponent `b`; the exact valuation
total still contains `b`. At `e=0`, `1<Gamma<2`, which is the final
noncrossing total and the clearest `O(L)` carry window. No assertion is
made that the actual `n`-step word selects that total.

### Exact candidate-window examples

At the last noncrossing total `s=U_n` and
`n=floor(17L/8)`, the exact controls give:

| r | L | n | s | Old candidate carries | New candidate carries | Upper carries excluded |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 163 | 346 | 639 | 109 | 79 | 30 |
| 5 | 487 | 1034 | 1919 | 321 | 231 | 90 |
| 6 | 1459 | 3100 | 5764 | 522 | 376 | 146 |
| 7 | 4375 | 9296 | 17290 | 1770 | 1277 | 493 |

These count the integers in the respective upper carry windows. They do
not count actual surviving source words: all four residual trajectories
are already known to descend before this fixed objective. The reduction
uses (9) and (16), including the exact source phase (15).

The old count can be certified without constructing large rational powers.
Since `n<3N`, the elementary finite-binomial/geometric comparison gives

    lambda*z*n/(3N) <= C_old <= lambda*z*n/(3N-n).

In every displayed case these two bounds give the same floored integer
carry endpoint. This is an exact enclosure, not a floating approximation.

## 6. Why the remaining lower carries cannot simply be discarded

A genuine residual example occupies the zero carry before crossing.
For `r=2`,

    L=19, N=524287, b=0, z=163443019.

Its first thirteen exact valuations are

    (1,2,5,1,3,2,2,3,2,2,1,2,2),

with total `s=28`. The odd checkpoints, including the source, are

    163443019, 245164529, 183873397, 17238131, 25857197,
    9696449, 7272337, 5454253, 2045345, 1534009, 1150507,
    1725761, 1294321, 970741.

Every checkpoint and every intermediate shortcut state is above `N`.
The exact affine values are

    lambda*z = 260580964381137/268435456,
    F_13     = 338611759/268435456 < 2,
    Y_*      = 970741,
    J        = 0.

Here `N<lambda*z<2N`; this is inside a near-crossing carry window with
the special source and every actual guard retained. The fourteenth
valuation is five and gives the first odd checkpoint below `N`, namely
`91007`. This example is **not** a counterexample to the fixed objective
`n=floor(17L/8)=40`, and it is outside the `r>=4` uniform proof range.
It prevents an unqualified assertion that the source constant `c_r`
forbids zero carry in every near-crossing prefix.

The same audit finds a surviving zero-carry prefix for `r=5`, at
`n=660,s=1327`, with `lambda*z/N` approximately `1.0881770663`.
That example lies inside the uniform proof range. It is likewise before
the fixed objective `n=1034`, and it passes all the new caps. Hence the
remaining low carries are a real arithmetic obstruction, not a defect
of the upper-window proof.

## 7. What remains open

At `n=floor(17L/8)`, the concrete remaining set consists of compositions
satisfying the source congruence (2), all barrier inequalities (6), a
deficient total obeying (8), and a carry in (16). The bounds above
strictly reduce the carry interval. They do not prove that this joint
set is empty.

The formal maximizer in Proposition 3 will typically fail the exact
source filter. Excluding it or its nearby formal competitors by an
estimate that depends on the *actual source* would be further progress.
Neither formal sharpness nor the rotation estimate supplies such a
pointwise source exclusion by itself.

## Verification

`verify_beatty_carry_pruning.py` records 88,828 exact assertions in
`beatty_carry_pruning_receipt.json`. It checks the polynomial-budget
base comparisons; the twelve rotation maxima and their order; the
fixed-total maximum on small exhaustive formal classes; actual residual
survivors, source congruences, every odd/shortcut guard, floor barriers,
and both carry caps; and the two zero-carry examples above.

The computations are controls on the written universal proofs. They do
not infer a uniform no-descent exclusion from finitely many trajectories.
