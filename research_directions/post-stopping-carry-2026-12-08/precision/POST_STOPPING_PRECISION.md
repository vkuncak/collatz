# Actual carry beyond a source-precision stopping point

Date: 8 December 2026. Baseline: merged PR #32,
`4a8096f4d986e6d04879616b3adec24a1005d384`.

## Result and scope

The previous actual stopping theorem remains valid after a **growing
increase in source precision**, with the same exponential carry bound.
If the old stopped word contains `ell` new odd checkpoints and
`0<=h<=ell`, put

    R = floor(31h/53)+1.

Decoding through cumulative valuation `U_p+R`, instead of `U_p`, gives
an actual stopped carry smaller than `(8/9)2^(-h)`. All completed
original-target guards follow, and the new stop is still before the
declared cut. Taking the already proved integer `h=J_r` gives
**151815572409111 additional source bits** at the first nonbase
parameter, without weakening the earlier upper bound `2^(-J_r)`.

There is an essential qualification: the next actual valuation can
swallow the added budget. The extension contains a checkpoint beyond
the old stop **if and only if its positive overshoot is at most R**.
No uniform bound on that overshoot is proved. This is a uniformly valid
enlarged-precision theorem, not a uniform lower bound on additional odd
steps. Exact fixed-cylinder lifting identifies this obstruction without
treating a parameter-dependent stopping point as a random residue.

A second result gives a finite, exact-credit refinement certificate.
It retains the original coefficient throughout. On the accessible base
source it certifies **66 further actual checkpoints** beyond the old
stopping prefix, with total carry still below `2^(-37)`. It then stops
with an unresolved crossing; no subsequent carry is silently included.
A separate complete base replay finds that checkpoint 216 is the first
odd checkpoint below the original target, at shortcut time 436. The
first shortcut descent occurs at time 435. These are base-only controls, not computations of
nonbase adaptive stopping words or a uniform full-cut estimate.

## 1. Retained source, target, and indices

Retain the complete prescribed source and original target:

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]
\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad
p=16,\quad t=S_p=51.
\]

The actual positive odd valuations satisfy
`2^(a_(i+1)) y_(i+1)=3y_i+1`, with `y_0=z`. The shortcut clock
starts at `H_r=2z`, so `y_i` occurs at time `1+S_i`. Put

\[
\kappa=\log_2 3,\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}},
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d,
\]
\[
\Delta=U_p-t,\quad \theta_p=\{(L+p+2)\kappa\},\quad
f_p=2^{-\theta_p}\in(1/2,1),\quad
\Gamma_p=2^{\Delta+\theta_p}.
\tag{1}
\]

The original cofactor normalization is unchanged:

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
e_i=\frac{2^LC_i}{3^{L+i+2}},\quad
e_{i+1}-e_i=\frac1{3\Gamma_i}.
\tag{2}
\]

These identities and the preceding actual stopping theorem are frozen in
[PRECISION_STOPPED_CARRY.md](../../source-carry-upper-bound-2026-12-08/precision/PRECISION_STOPPED_CARRY.md).
The present bounds require no assumed later target guards or future
critical total. Any later use to exclude the retained critical central
band still needs its complete feasibility, critical-total, endpoint,
and no-suffix hypotheses. The desired upper bound through `q` remains
unproved for the unbounded source family.

For a nonnegative integer relative budget `B`, let `W_B` be the complete
actual word after `P` with additional total at most `B`. Write

\[
\ell_B=|W_B|,\quad
\tau_B=p+\ell_B+1=\min\{i>p:S_i>t+B\},
\]
\[
w_h=S_{p+h}-t,\quad
A_B=\sum_{h=1}^{\ell_B}\frac{2^{w_h}}{3^{h+1}},\quad
e_{\tau_B}-e_{p+1}=\frac{A_B}{\Gamma_p}.
\tag{3}
\]

Source precision `t+B+1=52+B` bits determines `W_B`, `tau_B`, and
`A_B`. It need not determine `S_(tau_B)`. The last carry contribution
in (3) uses `S_(tau_B-1)`, not the unresolved next total.

## 2. A sharp refinement bound

### Lemma 1. Additional carry from additional precision

Fix integers `B'>B>=0`. Let `ell=ell_B` and
`k=ell_(B')-ell_B>=0`. If `k>=1`, then

\[
0<A_{B'}-A_B
\le \frac{2^{B'-k+1}}{3^{\ell+1}}
       \left(1-(2/3)^k\right)
\le\frac{2^{B'}}{3^{\ell+2}}.
\tag{4}
\]

For `k=0` the difference is zero. The last bound is sharp among words
sharing the fixed stopping word `W_B`. Dividing by the unchanged
`Gamma_p` gives the actual carry cost. Every newly completed checkpoint
also satisfies

\[
\Gamma_{p+\ell+j}\ge
\frac{\Gamma_p3^{\ell+j}}{2^{B'}},\qquad 1\le j\le k.
\tag{5}
\]

**Proof.** Positivity of the `k-j` remaining valuations gives
`w_(ell+j)<=B'-k+j`. Hence

\[
A_{B'}-A_B
\le\frac{2^{B'-k}}{3^\ell}
       \sum_{j=1}^k\frac{2^j}{3^{j+1}},
\]

which is the first bound in (4). The function
`2^(1-k)(1-(2/3)^k)` decreases for positive integer `k` and equals
`1/3` at `k=1`; its successive ratio is at most `5/6`.
This proves the last bound. To attain it, append one valuation that
takes the additional cumulative total from the old final total `w_ell`
to `B'`, and choose the following valuation to exceed the new budget.
The appended valuation is positive and exceeds the old remaining budget
because `B'>B`. The old stopping word is therefore retained.
Equation (5) follows directly from the original coefficient formula.
QED.

The fixed-word sharpness is also realized on a prescribed-source
parameter cylinder, by the source isometry in Section 4. It does not
claim sharpness for one specified ordinary parameter or a budget that
moves with that parameter.

## 3. The same exponential bound at a larger actual stopping time

Let

\[
\tau_0=\tau_\Delta,\quad \ell=\tau_0-p-1,
\quad
\tau_R=\min\{i>p:S_i>U_p+R\}.
\tag{6}
\]

The frozen initial-barrier result proves the guards through `tau_0-1`
and

\[
e_{\tau_0}-e_{p+1}
\le \frac{f_p2^{1-\ell}}3(1-(2/3)^\ell)
<\frac23\,2^{-\ell}.
\tag{7}
\]

For the empty word the left side is zero, and the strict final bound
still holds.

### Theorem 2. Actual enlarged-precision upper bound

For any integer `0<=h<=ell`, set

\[
R=\left\lfloor\frac{31h}{53}\right\rfloor+1.
\tag{8}
\]

Then all original-target guards hold through checkpoint `tau_R-1`,
`tau_R<q`, and

\[
\boxed{\quad
0\le e_{\tau_R}-e_{p+1}<\frac89\,2^{-h}<2^{-h}.
\quad}
\tag{9}
\]

Every newly completed checkpoint, if any, has

\[
\Gamma_i>3\cdot2^{h-1},\qquad \tau_0\le i<\tau_R.
\tag{10}
\]

The statement uses the actual source residue through `U_p+R+1` bits.
It makes no assumption about the first uncompleted valuation.

**Proof.** The exact inequality `3^53>2^84` implies

\[
2^R\le2\,(3/2)^h.
\tag{11}
\]

For `h>0` the inequality is strict; equality in this intermediate
comparison is harmless at `h=0`. Apply Lemma 1 with `B=Delta` and
`B'=Delta+R`. The extra carry is at most

\[
\frac{f_p2^R}{3^{\ell+2}}
\le\frac{2f_p}{9}\,2^{-h}
<\frac29\,2^{-h}.
\tag{12}
\]

Together with (7) and `ell>=h`, this proves (9), also when no checkpoint
is added. At a newly completed index `i=p+ell+j`, `j>=1`, (5) gives

\[
\Gamma_i\ge\frac{2^{\theta_p}3^{\ell+j}}{2^R}
\ge 2^{\theta_p}3^j2^{h-1}>3\cdot2^{h-1}>1.
\]

Thus its odd state exceeds `N` by the positive normalized-state identity.
Intermediate shortcut states are at least the smaller adjacent odd
checkpoint, so the original-target guards follow. Earlier checkpoints
already had their guards from the initial stopping theorem.

For the horizon, `Delta>=49` and `h<=ell<=Delta`. When `h>=1`,
`R<=h`; when `h=0`, `R=1<=Delta`. Positivity gives

\[
\tau_R-p\le\Delta+R+1\le2\Delta+1.
\]

The retained elementary bounds are
`Delta<3L/5-146/5` and `d>=51L/32-27/2`. Consequently

\[
d-(2\Delta+1)>
\frac{63L}{160}+\frac{439}{10}>0.
\]

Hence `tau_R<q`, with the original horizon unchanged. QED.

### Uniform source-dependent choice

The previously proved integer window is

\[
J_r=\left\lfloor
\frac{\lfloor84r/53\rfloor-6}
{\operatorname{bitlength}(6\cdot10^{16}(r+1))}
\right\rfloor\le\ell.
\tag{13}
\]

Its proof is in
[ACTUAL_EARLY_CARRY_UPPER_BOUND.md](../../source-carry-upper-bound-2026-12-08/dynamics/ACTUAL_EARLY_CARRY_UPPER_BOUND.md).
Use `h=J_r` in Theorem 2. At the first nonbase parameter,

    J_r = 259555656054285,
    R   = 151815572409111.

These are proved integer certificates; the corresponding astronomical
source residue has not been evaluated. The extra budget is of order
`r/log r`, still `o(m)`.

### Exact condition for a genuine post-stop extension

Define the positive overshoot

\[
\Omega=S_{\tau_0}-U_p\ge1.
\tag{14}
\]

Then `tau_R>tau_0` if and only if `Omega<=R`. In that case the number
of additional completed checkpoints is exactly `tau_R-tau_0`. If
`Omega>R`, both budgets stop at the same unresolved valuation. Theorem 2
is still true, but it has not added a single odd step. This distinction
prevents a growing bit budget from being mistaken for a proved growing
post-stop visit count.

## 4. Exact overshoot arithmetic and source-cylinder refinement

Fix a budget `B` and its stopping word of length `ell`, final additional
total `w`, and next checkpoint `b=p+ell+1`. Put

\[
\Omega=S_b-(t+B)\ge1,\qquad c=\Omega-1\ge0.
\]

The next valuation and its original entry coefficient are exactly

\[
a_b=B+1-w+c,
\qquad
\Gamma_b=\frac{\Gamma_p3^{\ell+1}}{2^{B+1+c}}.
\tag{15}
\]

In particular, at `B=Delta`,

\[
\Gamma_{\tau_0}
=2^{\theta_p-\Omega}3^{\ell+1},\qquad
\Gamma_{\tau_0}^{-1}
=\frac{f_p2^\Omega}{3^{\ell+1}}.
\tag{16}
\]

This computes the entry from the resolved overshoot; it never resets or
assumes the entry coefficient. The first additional carry contribution
is `1/(3Gamma_b)` and belongs to `e_(b+1)-e_b`.

### Proposition 3. Exact number of extra bits and fixed-cylinder counts

Starting from source precision `t+B+1`, exactly `Omega=c+1` extra bits
resolve the first crossing valuation and retain its terminal oddness.
Before the final bit, that valuation is still uncompleted. This is the
minimal precision **for determination from the source residue alone,
uniformly over its parameter cylinder**, not a complexity lower bound
for every possible method using a specified integer parameter.

For any fixed stopping cylinder modulo `2^B` in the parameter, its
`2^k` refinements modulo `2^(B+k)` have the exact counts

\[
\#\{\Omega=s\}=2^{k-s}\quad(1\le s\le k),\qquad
\#\{\Omega\ge k+1\}=1.
\tag{17}
\]

**Proof.** The finite decoder keeps an odd state modulo
`2^(B+1-w)`. The unresolved numerator is zero modulo this modulus.
An extra bit either keeps it zero or resolves its valuation, with an
odd quotient retained. At actual crossing total `B+Omega`, precision
`B+Omega+1` at `y_p` completes that valuation; precision one bit lower
does not.

The source isometry is
`v_2(z_j-z_k)=52+v_2(j-k)`. After dividing by the total `t=51` of
the fixed prefix, it gives a bijection from `j mod2^B` to odd `y_p`
residues modulo `2^(B+1)`. The complete stopping words correspond
bijectively to subsets of `{1,...,B}`, their cumulative endpoints.
Keeping the old word fixed leaves an arbitrary subset of the `k` new
positions `{B+1,...,B+k}`. Its first endpoint is `B+s` in exactly
`2^(k-s)` subsets, and the empty subset is the unique unresolved case.
This proves (17), including the two possible next lifts that establish
the asserted residue-level minimality. QED.

The isometry and complete-word precision are frozen in
[SOURCE_PRECISION_AND_LONG_WINDOWS.md](../../source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md).
Exact source residues are evaluated by the earlier modular formula,
which avoids constructing the full nonbase source.

The unique unresolved cylinders in (17) are nested. Their coherent
inverse parameter residues define a unique `2`-adic parameter `zeta`
inside the initial cylinder. For an ordinary parameter in that cylinder,

\[
c=v_2(j-\zeta)-B.
\tag{18}
\]

Indeed `c>=k` means exactly agreement with the unresolved residue
modulo `2^(B+k)`. The parameter `zeta` cannot equal an ordinary
nonnegative parameter: an actual positive state has `3y+1>0` and a
finite valuation. Formula (18) states the remaining arithmetic
proximity question; it does not bound it.

The counts in (17) are for a fixed budget and a complete finite residue
period. They give no probability or density assertion for the selected
ordinary `j`, for its zero high inverse bits, or for the moving budget
`B=Delta(j)`. In particular, a single exceptional refinement cylinder
cannot be discarded merely because it is a small fraction of a period.

## 5. A finite exact-credit continuation certificate

This construction uses Lemma 1 directly and is separate from the
static-barrier renewal ledger. It performs genuine source refinement
with the original normalization in (1).

Choose an integer `2<=h<=ell_Delta` and set

\[
T=2^{\Delta-h}.
\tag{19}
\]

The initial stopped word has `A_Delta<T` by (7). At any already decoded
budget `B>=Delta`, with length `ell` and exact rational `A=A_B<T`, put

\[
B_* =\left\lfloor
\log_2\bigl((T-A)3^{\ell+2}\bigr)
\right\rfloor.
\tag{20}
\]

All comparisons in (20) can be done exactly with positive integers;
no floating logarithm is needed.

### Corollary 4. Safe exact-credit refinement

If `B_*>B`, decode at any integer `B<B'<=B_*`. Then

\[
A_{B'}\le T,\qquad
e_{\tau_{B'}}-e_{p+1}\le f_p2^{-h}<2^{-h}.
\tag{21}
\]

Every completed checkpoint has its original-target guard. This can be
iterated, recomputing `A` and `B_*` after each refinement. Halt when
the next budget does not increase, when the credit is exhausted, when
a declared finite precision cap is reached, or when the required
number of visits through `q` has been certified. The procedure asserts
only the completed prefix at termination.

**Proof.** By (20), `2^(B')/3^(ell+2)<=T-A`. Lemma 1 therefore gives
`A_(B')<=T`; the carry identity and
`Gamma_p=2^Delta/f_p` prove (21). Every positive carry contribution at
a completed new checkpoint is at most the whole sum in (21), which is
strictly smaller than `2^(-h)<=1/4`. Thus `1/(3Gamma_i)<1/4`, so
`Gamma_i>4/3>1`, proving its guard. The fixed prefix already had its
guards. Applying the same argument to each actual refinement preserves
the original normalization and the same single total credit. QED.

The optional finite cap makes termination explicit: every accepted
refinement increases the integer budget. For the maximal-budget choice
`B'=B_*`, if a refinement adds no visit, its coefficient and length stay
unchanged; the next proposed maximum budget is the same, so the procedure
halts. A smaller chosen refinement can still leave room below that
maximum; a refinement clipped by the declared cap halts at the cap.
This is an exact
source-dependent stopping certificate, not a claim that refinements
continue to `q`. It has not supplied a positive lower bound on progress
at every stage.

The budget in (20) is the largest one justified by the sharp
phase-independent remaining-credit test in Lemma 1. A failed test does
not show that the actual next carry is large, only that this worst-case
cylinder bound has spent its available credit. If the completed count
reaches `d`, then the desired carry through `q` is certified; the usual
full-band transfer still retains all of its other hypotheses.

## 6. Exact finite controls and the accessible base

`verify_post_stopping_precision.py` checks small fixed-cylinder lifting
counts, the sharp refinement bound, minimal terminal-bit precision,
exact-credit arithmetic, and the enlarged-horizon inequalities. Nonbase
controls use finite modular source residues at fixed modest budgets;
they do not reach those parameters' first moving-barrier stop.

The base `r=4`, `L=163` has `U_p=116`, `Delta=65`, and old stop
`tau_0=54`, with `ell=37`, `S_54=117`, and `Omega=1`. Theorem 2 with
the measured choice `h=37` uses `R=22`. Source precision 139 bits
decodes through checkpoint 67, giving `tau_R=68`: **14 genuinely
additional checkpoints**. Their guards and the carry upper bound are
checked against an independent exact integer trajectory.

For the exact-credit iteration with the same `h=37`, the successive
relative budgets are

    65, 89, 115, 129, 145, 159, 173, 184, 191, 193.

The completed counts after `P` are

    37, 53, 62, 72, 81, 90, 97, 101, 103, 103.

The last source precision is 245 bits. It certifies checkpoints through
119 and the carry `e_120-e_17<2^(-37)`: **66 additional completed
checkpoints** beyond the original prefix ending at 53. The final
refinement adds no visit, and the credit rule stops. No estimate after
checkpoint 119 is included in that certificate.

A separate independent replay of the complete accessible base finds
that checkpoint 216 is the first odd checkpoint below the original target:

    S_216 = 435, U_216 = 433, q = 263.

Its shortcut time, with the clock starting at `H_r=2z`, is
`1+S_216=436`. Direct shortcut replay gives the first descent below
`N` one step earlier, at time 435: the state then is `2*y_216`, and
`2*y_216<N<4*y_216`. Thus time 435 is the first shortcut descent,
whereas 436 is the time of the first odd checkpoint below the target.

The carry before including that first odd checkpoint below the target is
`e_216-e_17<1/2`; it uses only checkpoints through 215. The positive
contribution at 216 belongs instead to `e_217-e_216`. The replay also
records actual static-barrier stops for the sibling renewal analysis,
ending at that odd checkpoint. It does not treat the unguarded continuation
through `q` as a survivor. Exact rational values, source precisions,
counts, and dependency hashes are retained in `validation.json`.

## What remains for a uniform post-stopping bound

The source-congruence question is now precise: control the exceptional
overshoots that consume a proposed precision increase, or prove enough
success of an exact-credit rule while accounting for every original
entry coefficient. A fixed-period lifting count is not such a bound.
The one-stage theorem proves that a growing extra valuation budget is
safe; the source must still force that budget to contain enough actual
new visits. No uniform full-cut carry estimate, central-band exclusion,
or wider Collatz conclusion is asserted.

Run the targeted controls from the repository root:

```sh
python research_directions/post-stopping-carry-2026-12-08/precision/verify_post_stopping_precision.py
```
