# Exact source-conditioned extrema and a limit of interval exclusion

## Status and scope

This note concerns the residual-family carry problem, with the prescribed
source, the original target, and the cumulative no-descent barriers retained.
It proves exact minimum and maximum formal offsets after an arbitrary known
source cylinder. It then proves a limitation of these sharp bounds: at the
last permitted total, an exact surviving prefix with at least thirteen odd
steps left always leaves an interval containing an odd endpoint.

The interval statement is not an existence theorem for an actual word. The
discrete set of attainable offsets can have gaps inside its interval hull.
That distinction is the reason to continue with the exact bridge problem.

Definitions and prior results are from the merged snapshot
`ad211f1a04e0b35d628805c34f89c1c7b7f92b58`, whose research tree agrees with
`c4fe56e9e301c65a839e419c111017dfa440881a`:

- `research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md`;
- `research_directions/residual-carry-lifting/CARRY_PRECISION_AND_FINITE_LIFTING.md`;
- `research_report/sections/source_cylinders.tex` and its included proofs.

No claim of literature priority is made. All new calculations below are
elementary exact identities or inequalities, with proofs supplied here.

## 1. Notation and the formal completion class

Use the residual notation

    r >= 4, L = 2*3^r+1, N = 2^L-1, A = L+2,
    H = (3^A+c)/64, b = v_2(H), z = H/2^b,
    T0 = L+6+b, kappa = log_2(3),
    U_i = floor((A+i)*kappa)-T0,
    Gamma_i = 3^(A+i)/2^(T0+S_i).

Here `c=13` for even `r` and `c=29` for odd `r`. Assume `Gamma_0>1`.
The useful horizon is `1 <= n <= 3L-2`, including `n=floor(17L/8)`.
For an actual word, survival above the original target `N` is equivalent
to `S_i <= U_i` at every cumulative division count. The full source filter
is always

    B_n = 2^s - 3^n*z (mod 2^(s+1)),
    B_n = sum_(i=0)^(n-1) 3^(n-1-i)*2^S_i, S_0=0, S_n=s.

Fix `1 <= h <= s`. The first `h` source bits specify the completed odd
positions

    0=S_0<S_1<...<S_p<h,       S_(p+1)>=h,       p<n.

The second inequality is a censoring condition; it is not an extra exact
valuation. These data are equivalent to retaining the partial source
filter modulo `2^h`. For example, `h=S_p+1` retains exactly the completed
prefix and supplies no further constraint on the next valuation.

Let `C` be the class of positive `n`-part compositions of `s` with these
fixed prefix positions, this censoring condition, and all `S_i<=U_i`.
No member of `C` is called actual unless it also satisfies the complete
source filter.

## 2. Exact two-sided extrema

Assume the fixed positions satisfy their barriers. The class `C` is nonempty
if and only if

    s <= U_n,
    h+n-p-1 <= s,
    h <= U_(p+1).                                             (1)

The second condition also implies `s>=n`, since `h>=p+1`.
For `p+1 <= i <= n-1` put

    L_i = h+i-p-1,
    V_i = min(U_i, s-n+i).

Define `B_minus` and `B_plus` by keeping the known summands for `0<=i<=p`
and substituting `L_i` and `V_i`, respectively, in every later summand.
Then

    min_C B_n = B_minus,       max_C B_n = B_plus.             (2)

**Proof.** Every unknown position is at least `h+i-p-1`, since the next
position is at least `h` and subsequent increments are positive. Every
unknown position is at most `U_i` and at most `s-n+i`, since the remaining
parts are positive. These bounds give (1) and (2) as necessary inequalities.

Conversely, the sequence `U_i` has increments one or two. Condition (1)
therefore places the whole lower profile below the barriers, and below
the terminal feasibility line. It is strictly increasing and joins the
known prefix and the terminal position `s`. The sequence
`min(U_i,s-n+i)` also has increments at least one; its first unknown
position is at least `h`, and its terminal position is `s`. Both profiles
are feasible. Each summand of `B_n` increases with its own position, so
these two feasible profiles attain the bounds. This also covers `p=n-1`,
when there are no unknown interior positions and the offset is fixed. QED.

The corresponding exact endpoint interval hull is

    I = [(3^n*z+B_minus)/2^s, (3^n*z+B_plus)/2^s].             (3)

Intersecting it with the odd integers gives the sharp interval-only carry
test after those source bits. It is stronger than keeping only an upper
offset bound. It does not replace discrete membership in the offset set.

## 3. A twelve-term lower rotation estimate

Let `f(x)=2^(-{x})`, where braces denote fractional part. Then

    sum_(j=0)^11 f(x+j*kappa) >= 2960239/354294 > 8            (4)

for every real `x`.

**Proof.** Between the twelve distinct breakpoints
`x={-t*kappa}`, `0<=t<=11`, the sum decreases exponentially. At a
breakpoint one summand jumps upward by `1/2`. Its infimum is therefore
the minimum, over `t`, of the right-hand breakpoint value

    W_t = sum_(j=0)^11 f((j-t)*kappa)

minus `1/2`. The integer-power comparisons already used for the upper
rotation bound give

    floor(j*kappa) = 0,1,3,4,6,7,9,11,12,14,15,17,19

for `j=0,...,12`. For `u=t+1`, the difference
`W_(t+1)-W_t = f(-u*kappa)-f((12-u)*kappa)` is positive: the ratio of
these two terms is `3^12/2^19>1`. Hence `W_0` is the smallest breakpoint
value. Direct exact summation gives

    W_0 = 1568693/177147,
    W_0-1/2 = 2960239/354294.

This proves (4). In fact the infimum is not attained, but the weak
inequality is sufficient below. QED.

## 4. Thirteen unknown odd steps prevent an empty interval hull

Suppose an actual prefix of `p` odd steps survives, take `h=S_p+1`, and
set the terminal total to the last noncrossing value `s=U_n`. Put

    m=n-p, u=U_n-S_p, Gamma=Gamma_n,
    Lambda=3^m/2^u=Gamma/Gamma_p.

The tail's minimum and maximum offsets are

    F_minus = Lambda*(1-(2/3)^m),
    F_plus  = Lambda/3
              +(Gamma/3)*sum_(j=1)^(m-1) f((A+p+j)*kappa).   (5)

The common contribution of the known prefix cancels in their difference.
Thus the width `W` of (3) is

    W = (Gamma/3)*sum_(j=1)^(m-1) f((A+p+j)*kappa)
         -(2/3)*Lambda+Lambda*(2/3)^m.                        (6)

If `m>=13`, then

    W > 2251651/1062882 > 2.                                 (7)

In particular, the sharp interval (3) contains an odd integer and the
interval-only carry test cannot exclude all candidates.

**Proof.** At `s=U_n`, one has `1<Gamma<2`. The upper terminal feasibility
line never cuts the barriers: `U_n-U_(p+j)>=m-j`. The minimum unknown
tail positions are `j`, and the maximum positions are `U_(p+j)-S_p`.
Substitution into the affine numerator gives (5) and (6).

The prefix survives, so `Gamma_p>1` and `0<Lambda<Gamma`. If `m>=13`,
retain twelve of the positive terms in (6), use (4), and discard its
last positive term. This gives

    W > (Gamma/3)*(2960239/354294-2)
      > 2251651/1062882 > 2.

Every closed real interval of width greater than two contains an odd
integer. Its lower endpoint is above `N`: indeed `lambda*z>Gamma*N>N`
and the offset is positive. The resulting odd integer therefore gives
a nonnegative carry relative to the least odd integer above `lambda*z`.
It need not be attained by a member of `C`, and need not satisfy the
complete source filter. QED.

The constant thirteen belongs to this interval statement, not to an
actual stopping-time bound. A separate exact phase sweep finds formal
barrier phases with width `260337/131072<2` for twelve remaining steps.
That finite check illustrates why the thirteen-step statement is not
silently asserted for every smaller depth. It does not exhibit a
residual-family survivor or a Collatz counterexample.

### Corollary: an arbitrary censored source cylinder costs at most one step

For any nonempty class in section 2 at `s=U_n`, if `n-p>=14`, its
endpoint interval hull has width greater than two, even when
`h>S_p+1` specifies additional even inputs before the next unknown odd
position.

**Proof.** Restrict to the nonempty subclass with
`S_(p+1)=U_(p+1)`. It respects the censoring condition by (1), and its
first new valuation is positive. There are at least thirteen odd steps
left after this checkpoint. The calculation (5)--(7) uses only the
fixed prefix positions and `Gamma_(p+1)>1`; it does not require this
formal checkpoint to be an integer. It therefore proves a width
greater than two for this subclass. The interval hull of the full
class contains that interval. Original-target lower heights follow
from the same positive coefficient and offset argument as before.
No additional bits of the prescribed source are assumed; the subclass
is only a formal subset of the given partial-source class. QED.

## 5. Consequence for the next proof obligation

The positive next object is the discrete offset set

    B(m,u;barU) = {sum_(j=0)^(m-1)3^(m-1-j)*2^T_j :
                   T_0=0<T_1<...<T_m=u, T_j<=barU_j}.

For a known forward checkpoint `x` and an integral backward checkpoint
`Z`, the exact bridge question is

    2^u*Z-3^m*x in B(m,u;barU).                               (8)

The interval in (3) is exactly the hull relaxation of (8). Equation (7)
and its censored version prove that further sharpening this hull,
without another arithmetic constraint, cannot finish the fixed-total
exclusion with thirteen steps after an exact prefix, or fourteen
after an arbitrary censored cylinder. The sibling prefix--suffix branch supplies a
complete reverse recursion for (8), with bounded-depth tests labelled
as necessary relaxations. Its modest finite gains beyond the terminal
modulo-three obstruction motivate a study of source-conditioned holes
in this discrete set, not a claim that the remaining set is already empty.

## Reproducible controls

`verify_source_conditioned_extrema.py` uses only exact integers and rational
numbers. It exhausts small barrier/composition/censoring classes, checks both
attained extrema and partial-source cylinders, checks all twelve rotation
breakpoints and their left limits, and checks the thirteen-step width bound
over the finite phase partition for a stated range. These controls supplement
the proofs; they are not an exhaustive verification of the residual family.
