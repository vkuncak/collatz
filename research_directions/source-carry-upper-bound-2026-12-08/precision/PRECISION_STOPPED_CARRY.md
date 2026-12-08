# Actual carry bounds at an adaptive source-precision stopping time

Date: 8 December 2026. Baseline:
`d0f5c28f4d1c4d38492347faa4603fc5eb983255` (merged PR #31).

## Result and scope

This note proves an **actual upper bound**, without assuming later target
guards. Stop immediately before the cumulative valuation first exceeds the
initial barrier `U_p`. If `tau` is the first index with `S_tau>U_p`, the
normalized carry accumulated through that stopping prefix satisfies

\[
\boxed{\quad
0\le e_\tau-e_{p+1}<2^{-J_r},\qquad
J_r=\left\lfloor
\frac{\lfloor84r/53\rfloor-6}
{\operatorname{bitlength}(6\cdot10^{16}(r+1))}
\right\rfloor.
\quad}                                                     \tag{1}
\]

At the first nonbase certified parameter, `J_r=259555656054285`.
The stopping prefix contains the previously proved growing shallow-free
window and can be longer. Its length is determined exactly by a finite
source residue, including the terminal-oddness bit. This does not require
constructing the entire enormous integer source.

The stopping index is nevertheless before the declared cut. We also give
a source-precision certificate for an upper bound through that full cut,
and calculate the precision requirement of its elementary remaining-tail
estimate. The certificate is rigorous, but this note does **not** prove
the desired full-cut estimate `e_(q+1)-e_(p+1)<=m/60` for the unbounded
source family. No entropy inference is drawn from the zero high bits of
one fixed ordinary parameter.

## 1. Retained source, target, and carry

Retain the complete source and original-target convention:

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]
\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad
p=16,\quad t=S_p=51,
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d,
\]
\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\kappa=\log_2 3,\quad
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}}.
\tag{2}
\]

The `a_i` and `S_i` below are actual positive odd-trajectory valuations
unless a separate extremal formal word is expressly specified. The exact
integral source cofactor and normalized carry satisfy

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
e_i=\frac{2^L C_i}{3^{L+i+2}},\quad
e_{i+1}-e_i=\frac1{3\Gamma_i}.
\tag{3}
\]

These are the frozen identities in
[CARRY_TELESCOPING_AND_OBSTRUCTIONS.md](../../source-occupation-2026-12-08/occupation/CARRY_TELESCOPING_AND_OBSTRUCTIONS.md).
The shift of indices in (3) matters: a contribution at checkpoint `i`
belongs to `e_(i+1)-e_i`.

The later upper bound through the full cut assumes the original barriers
through `q`. The subsequent transfer to a central-band exclusion retains
the feasibility, critical total `s=U_n`, endpoint arithmetic, and no-suffix
band hypotheses of the inherited loss theorem. No actual future critical
total is inferred from failure of its strict loss test. The upper bound
up to the stopping time assumes neither later guards nor a future total.

## 2. A sharp carry bound from a cumulative valuation budget

Fix a nonnegative integer `B` and suppose a prefix of `ell` further positive valuations after
`P` has cumulative sums `w_h=S_(p+h)-t`, with `w_ell<=B`. Define

\[
A_\ell=\sum_{h=1}^{\ell}\frac{2^{w_h}}{3^{h+1}}.
\tag{4}
\]

The exact carry increment contributed by these visits is

\[
e_{p+\ell+1}-e_{p+1}=A_\ell/\Gamma_p.
\tag{5}
\]

### Theorem 1. Cumulative-budget upper bound

For `1<=ell<=B`,

\[
\boxed{\quad
e_{p+\ell+1}-e_{p+1}
\le\frac{2^{B-\ell+1}}{3\Gamma_p}
       \left(1-(2/3)^\ell\right).
\quad}                                                     \tag{6}
\]

The bound is sharp among positive words with this length and budget.
For `ell=0` the carry increment is zero.

**Proof.** Positivity of the remaining `ell-h` increments gives
`w_h<=B-ell+h`. Substitute this in (4) and sum the geometric series:

\[
A_\ell\le2^{B-\ell}\sum_{h=1}^{\ell}\frac{2^h}{3^{h+1}}
=\frac{2^{B-\ell+1}}3\left(1-(2/3)^\ell\right).
\]

The word `(B-ell+1,1,...,1)` attains all the cumulative upper bounds
simultaneously. Equation (5) proves (6). The sharpness assertion concerns
this budget information; it does not assert that the maximizing word is
the continuation of a specified ordinary parameter. QED.

One may use the actual final total `w_ell` in place of `B` for a stronger
bound. The exact rational `A_ell` can be computed from the finite word
without constructing `L` or `z`; only the final scaling `Gamma_p^-1`
depends on the enormous source height.

## 3. The adaptive initial-barrier stopping time

Put

\[
\Delta=U_p-t,\quad \theta_p=\{(L+p+2)\kappa\},\quad
f_p=2^{-\theta_p}\in(1/2,1),
\]
\[
\tau=\min\{i>p:S_i>U_p\},\qquad
\ell=\tau-p-1.
\tag{7}
\]

Positivity of the valuations ensures existence and `0<=ell<=Delta`.
Here `Delta>=49` on the certified progression.

### Theorem 2. Actual stopped carry and automatic guards

All original-target guards hold through checkpoint `tau-1`. The completed
prefix before `tau` obeys

\[
\boxed{\quad
0\le e_\tau-e_{p+1}
\le\frac{f_p2^{1-\ell}}3\left(1-(2/3)^\ell\right)
\le f_p/9<1/9.
\quad}                                                     \tag{8}
\]

Moreover `tau<q`. No guard or valuation at `tau` is assumed by (8).

**Proof.** For `1<=h<=ell`, `S_(p+h)<=U_p`, hence

\[
\Gamma_{p+h}
=\Gamma_p\frac{3^h}{2^{S_{p+h}-t}}
\ge\frac{\Gamma_p}{2^\Delta}3^h
=2^{\theta_p}3^h>3^h.
\]

Thus the odd states exceed `N`, by the positive normalized-state identity,
and the original-target coefficient barriers hold. The already certified
prefix has its guards, and intermediate shortcut states are at least the
smaller adjacent odd checkpoint.

Apply (6) with `B=Delta`; `2^Delta/Gamma_p=f_p`. For integer `ell>=1`,
the function `2^(1-ell)(1-(2/3)^ell)` decreases: its next-value ratio is

\[
\frac12\frac{1-(2/3)^{\ell+1}}{1-(2/3)^\ell}\le5/6<1.
\]

At `ell=1` it equals `1/3`, proving the uniform `f_p/9` bound; the empty
case gives zero. Notice that the last carry contribution in (8) uses
`S_(tau-1)`. Although the next valuation is not specified, `e_tau` is
already determined by the cofactor recurrence.

Finally `kappa<8/5` gives `Delta<3L/5-146/5`, while
`d>=51L/32-27/2`. Therefore `Delta+1<d` for `L>=163`; since
`tau-p=ell+1<=Delta+1`, the stop lies strictly before `q`. QED.

### Corollary 2.1. Source-sensitive exponential improvement

Let `H_r^early` be the actual initial window proved in
[SOURCE_TIME_AND_SHALLOW_ENTRY.md](../../source-occupation-2026-12-08/source/SOURCE_TIME_AND_SHALLOW_ENTRY.md):

\[
A_r=3^r+21,\quad D_r=2\cdot10^{16}(r+1+\ln A_r),\quad
H_r^{\rm early}=\left\lfloor\frac{\ln(A_r/54)}{\ln D_r}\right\rfloor.
\]

Then `ell>=H_r^early>=J_r`, where `J_r` is the integer in (1), and

\[
e_\tau-e_{p+1}<2^{-H_r^{\rm early}}\le2^{-J_r}.
\tag{9}
\]

**Proof.** The inherited proof gives `V_(p+h)=S_(p+h)+3<A_r` for
`1<=h<=H_r^early`, without later guards. Thus
`S_(p+h)<A_r-3=L/2+35/2`. On the other hand `kappa>3/2` gives
`U_p>L/2+19`. These checkpoints all precede the first crossing of
`U_p`, so `ell>=H_r^early`. Insert this lower bound in (8): for a
nonempty prefix its carry is strictly less than
`(2/3)2^(-ell)<=2^(-H_r^early)`; the empty case is immediate.
The strengthened integer certificate `J_r<=H_r^early` is proved in
[ACTUAL_EARLY_CARRY_UPPER_BOUND.md](../dynamics/ACTUAL_EARLY_CARRY_UPPER_BOUND.md),
Section 3, using `3^53>2^84` and
`D_r<6*10^16(r+1)<2^bitlength(6*10^16(r+1))`. QED.

This upper bound covers the entire adaptive prefix before the first
valuation-budget crossing, including any additional steps beyond the
previous fixed initial window. It does not bound the subsequent carry
from that crossing to `q`.

## 4. Exact decoding at finite source precision

For an arbitrary relative budget `B`, put `K=t+B`. The residue of `z`
modulo `2^(K+1)` determines exactly the complete valuations after `P`
whose additional cumulative total is at most `B`. The extra bit is
essential: it certifies the odd terminal state of each completed word.

### Proposition 3. Source-residue decoder

Let `x=y_p`, supplied modulo `2^(B+1)`. Maintain a completed total `w`,
the odd state residue `v` modulo `2^b`, and `b=B+1-w`, initially
`w=0`, `b=B+1`.

* If `3v+1` is nonzero modulo `2^b`, its exact valuation `a<b` is
  known. Append `a`, replace `w` by `w+a`, and replace `v` by
  `(3v+1)/2^a` modulo `2^(b-a)`.
* If `3v+1` is zero modulo `2^b`, stop. The next actual valuation is
  at least `b`, so its completed cumulative total would exceed `B`.

The algorithm terminates after at most `B` completed valuations. Its
output is exactly the actual stopping prefix for that budget, together
with the lower bound on the next valuation. It determines `A_ell` and
therefore the carry in (5), even though the next valuation is unknown.

**Proof.** At each step the invariant is that the actual odd state has
residue `v` modulo `2^b`. A nonzero numerator residue fixes its valuation
below `b`; division preserves the stated smaller modulus and leaves an
odd residue. This is equivalent to retaining terminal oddness. A zero
numerator residue implies `a>=b=B+1-w`, which is precisely exhaustion
of the valuation budget. Each successful step increases `w` by at least
one, and at `w=B` the one-bit odd residue necessarily stops. QED.

At the adaptive budget `B=Delta`, this uses `z mod 2^(U_p+1)` and
returns `ell=tau-p-1`. It determines the index `tau`, not `S_tau`.
That distinction is compatible with (8), whose last cofactor update uses
only the preceding cumulative sum.

Dropping the terminal bit is unsafe. For example the odd residues 1 and
5 agree modulo four. Their next valuations are respectively two and
four. At budget `B=2`, one completes a valuation and the other completes
none; the modulus eight, not four, distinguishes them.

### Exact modular evaluation of the prescribed source

The necessary residue can be evaluated without constructing `L` or `z`.
For any requested source precision `k>=1`, compute

\[
u\equiv3^r\pmod{2^{k+4}},\qquad
v\equiv2u+3\pmod{2^{k+5}},
\]
\[
z\pmod{2^k}
=\frac{(3^v+13)\bmod2^{k+7}}{128}.
\tag{10}
\]

The numerator remainder is divisible by 128 on the certified progression.
The formula uses the order of three modulo `2^(k+7)`, which divides
`2^(k+5)`, and `L+2=2*3^r+3`. The affine prefix formula
`x=(3^p z+B(P))/2^t` then gives `x mod2^(B+1)` from the source precision
`k=t+B+1`.

Standard modular powering takes polynomially many bit operations in the
requested precision and the bit length of `r`. This is not a claim that
precision proportional to `L` is practical at a nonbase parameter: the
necessary number of output bits is itself astronomical.

## 5. Parameter pruning retains an exact condition, not an entropy bound

The frozen isometry `v2(z_j-z_k)=52+v2(j-k)` makes
`j mod2^B -> x(j) mod2^(B+1)` a bijection onto the odd residues.
For fixed `B`, the stopping-prefix words in Proposition 3 are exactly
the positive compositions with total at most `B`, including the empty
word. There are `2^B` such words, one for each parameter residue.

To see uniqueness, a word of total `w<=B` has a terminal residue
`x_ell=-3^(-1) mod2^(B+1-w)` imposed by the stopping condition. Its
affine inverse gives one initial odd residue modulo `2^(B+1)`. Conversely
the decoder gives one such word for each odd residue. Equivalently,
cumulative endpoints are a subset of `{1,...,B}`; words with `ell`
parts number `binom(B,ell)`.

If the ordinary parameter is known to satisfy `0<=j<=J`, a word whose
inverse residue is `j_B` modulo `2^B` has exactly

\[
\max\left\{0,\ 1+\left\lfloor\frac{J-j_B}{2^B}\right\rfloor\right\}
\tag{11}
\]

possible ordinary parameters in this interval. Once `2^B>J`, it survives
exactly when `j_B<=J`. For a specified `j`, inverse bits above its ordinary
bit length must all be zero. These are exact pruning rules.

The binomial counts refer to a complete fixed residue period. They do
not prove a bound for the one record of a fixed small `j`, nor can they
be substituted at the parameter-dependent budget `Delta(j)`. The useful
certificate is the actual finite word and its rational `A_ell`, not an
assumed random distribution of its inverse bits.

For each fixed `B` and `1<=ell<=B`, the extremal word in Theorem 1
is therefore the actual stopping word on one parameter class modulo
`2^B`. That class has arbitrarily large ordinary representatives, whose
protected fixed word is guarded. Thus the normalized budget bound is
also sharp over the prescribed source family when `B` and `ell` are
fixed before choosing the parameter. This does not assert sharpness
on the moving budget `B=Delta(j)` or at a specified ordinary `j`.

## 6. A finite-precision upper certificate through the declared cut

Suppose the actual prefix remains guarded through `q`. Decode at relative
budget `B` and retain the first `u=min(ell,d)` completed visits, with their
exact contribution `A_u/Gamma_p`. If `u=d`, this is the entire desired
carry increment. If `u<d`, the rotation upper bound gives

\[
\boxed{\quad
e_{q+1}-e_{p+1}
\le\frac{A_u}{\Gamma_p}
 +\frac{\beta(d-u)+3/5}{3},\qquad
\beta=\frac{36341}{50000}.
\quad}                                                     \tag{12}
\]

**Proof.** The known contribution is exact by (5). At each remaining
guarded position, `Gamma_i^-1=f_i 2^(-delta_i)<=f_i`. Apply the frozen
rotation upper bound to the single remaining interval and divide by
three. No source bits beyond the decoder's declared precision have been
inferred. QED.

If the right side of (12) is at most `m/60`, the established carry-loss
transfer excludes the full retained critical central band for `m>=2593`.
This is a finite certificate with a proved transfer, not an assertion
that the certificate passes for every parameter.

The elementary tail price makes its precision requirement explicit. For
`u<d`, nonnegativity of the known carry makes the following necessary
for this particular certificate to pass:

\[
u\ge d-\left\lfloor\frac{2500m-30000}{36341}\right\rfloor.
\tag{13}
\]

Since `u<=ell<=B`, its relative bit budget must be at least the right
side. Its asymptotic leading coefficient is

\[
\frac34-\frac{2500}{36341}
=\frac{99023}{145364}=0.681207\ldots
\tag{14}
\]

times `m`, before adding the fixed 52 source bits. This is a limitation
of (12)'s phase-uniform tail estimate, not a lower bound on every possible
proof method or source certificate. At the special stopped budget
`B=Delta`, the adaptive prefix has at most `Delta` visits, far fewer
than (13) eventually. The actual exponentially small carry in (9) thus
does not by itself finish the full-cut target.

## Verification scope

`verify_precision.py` verifies the decoder against larger-precision
source residues, retains terminal oddness and the stop inequality, tests
the exact finite stopping-word bijection and inverse-parameter rule,
and compares the budget maximum with exhaustive small compositions.
The one materialized source is the already accessible base parameter;
nonbase controls use finite modular residues only. No nonbase full
trajectory, linearly large source precision, or full-cut bound is
represented as computed. The uniform upper bounds above have ordinary
proofs; the receipt records only the finite controls actually executed.

Run the targeted suite from the repository root with

```sh
python research_directions/source-carry-upper-bound-2026-12-08/precision/verify_precision.py
```

For a finite actual-source prefix certificate, the same driver accepts
an ordinary parameter and a relative valuation budget, for example

```sh
python research_directions/source-carry-upper-bound-2026-12-08/precision/verify_precision.py --decode-j 1 --budget 128
```

This outputs the completed valuations, the next-valuation lower bound,
and the exact rational coefficient `A_ell` in (5). Its output expressly
does not claim the next exact valuation or a full-cut carry bound.
