# Dyadic occupation profiles and the span cost of signed returns

Date: 8 December 2026. Baseline: `b0234f3` on `main`.

## Result and scope

This note strengthens two necessary conditions for the same prescribed-source,
critical-total central-band survivor studied in the frozen
[aggregate calibration](../../source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md)
and [signed-return note](../../occupation-and-switch-extensions-2026-12-08/RETURN_DICTIONARY_AND_SIGN_CHANGES.md).
First, retaining the disjoint exposed and unexposed rotation intervals gives
a stronger four-level occupation criterion. Second, an affine Diophantine
separation bound charges every return by its length; no long return is
discarded. The two bounds together force more coefficient sign changes.

These are proved implications from the existing survivor hypotheses, and
sufficient exclusion criteria when a contrary source-dependent upper bound
is available. **No such upper bound is proved here.** Neither the full
central-band problem nor original-target coefficient crossing is settled.
The finite controls below are distinct from the ordinary uniform proofs.

## 1. Unchanged contract and notation

Retain all feasibility, source, endpoint, and original-target hypotheses of
the aggregate calibration, including

\[
\begin{gathered}
r=4+2^{54}j,\ j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/128,\quad p=16,\quad t=S_p=51,\\
n=\lfloor17L/8\rfloor,\quad s=U_n,\quad m=n-p,\\
d=\lfloor3m/4\rfloor,\quad q=p+d,\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad\kappa=\log_2 3.
\end{gathered}
\]

The actual odd trajectory from `z` has positive exact valuations, cumulative
sums `S_i`, and original coefficients

\[
\Gamma_i=3^{L+i+2}/2^{L+7+S_i}
=2^{\delta_i+\theta_i},\quad
\delta_i=U_i-S_i\ge0,\quad
\theta_i=\{(L+i+2)\kappa\}\in(0,1).
\]

Every barrier through `q`, including the preceding original-target guards,
is retained. Let `f_i=2^{-theta_i}` and write

\[
H_d=\sum_{i=p+1}^{q}f_i,\qquad
H_{\rm tail}=\sum_{i=q+1}^{n-1}f_i,\qquad
R_d=\sum_{i=p+1}^{q}f_i2^{-\delta_i}.
\]

The tail contains `h=m-1-d` terms. At the declared critical total a
feasible prefix has a positive upper-profile completion; no suffix is
fixed. Put `Gamma=3^(L+n+2)/2^(L+7+s)` for the declared terminal total
`s=U_n`, and `Lambda=3^m/2^(s-t)`. For a full actual survivor this `Gamma`
equals its actual `Gamma_n`; a merely exposed feasible prefix does not
yet assert its future total. Retain

\[
\begin{gathered}
A=\Lambda/3+(\Gamma/3)(H_d+H_{\rm tail}),\quad
a=1+\Lambda,\quad c=62\Gamma/3,\quad W=A-c-a>0,\\
a+W/3\le Y-\Lambda x\le a+2W/3.
\end{gathered}
\]

Here `x=y_p`; `Y` retains oddness, nondivisibility by three, exact-source
compatibility and `Y>=N`. An actual critical-total central-band survivor
necessarily fails the strict aggregate-loss test. Its precise necessary
inequality, valid also for any feasible failure of that test, is

\[
H_d-R_d\le\frac23(H_d+H_{\rm tail})+C,\qquad
C=\frac{62}{3}-\frac2\Gamma-\frac4{3\Gamma_p}<\frac{59}{3}.
\tag{1}
\]

The strict upper bound uses `1<Gamma<2` and `Gamma_p>24`. The frozen uniform
rotation theorem gives, for any interval of `v` consecutive indices,

\[
\alpha v-\frac35\le\sum f_i\le\beta v+\frac35,\qquad
\alpha=\frac{7159}{10000},\quad\beta=\frac{36341}{50000}.
\tag{2}
\]

All the results below use the fixed `q` above. They neither change the
cut nor extend the established guard equivalence beyond `n<=3L-2`.

## 2. A four-level occupation criterion

For `v=0,1,2,3`, define the nested shallow counts

\[
E_v=\#\{i:p<i\le q,\ \delta_i\le v\}.
\]

### Theorem 1. Necessary dyadic occupation profile

Every feasible failure of (1)'s strict loss test satisfies

\[
\boxed{\quad
8E_0+4E_1+2E_2+E_3
>\frac{233093}{600000}m-\frac{324055155}{1000000}.
\quad}
\tag{3}
\]

Consequently, a feasible prefix with the reverse weak inequality in (3)
excludes every remaining completion from the declared central band.

**Proof.** Define the weighted shallow mass

\[
J=\sum_{\substack{p<i\le q\\\delta_i\le3}}
f_i\bigl(16\,2^{-\delta_i}-1\bigr).
\]

For `delta_i>=4`, `2^(-delta_i)<=1/16`; therefore
`R_d<=(H_d+J)/16`. Combining this with (1) gives

\[
J\ge\frac{13}{3}H_d-\frac{32}{3}H_{\rm tail}-16C
>\frac{13\alpha}{3}d-\frac{32\beta}{3}h-9-\frac{944}{3}.
\tag{4}
\]

The remainder error is exactly `(13+32)/5=9`. Since
`d>=3(m-1)/4` and `h<= (m-1)/4`, the right side is at least

\[
\left(\frac{13\alpha}{4}-\frac{8\beta}{3}\right)(m-1)
-\frac{971}{3}
=\frac{233093}{600000}m-\frac{324055155}{1000000}.
\tag{5}
\]

At slack exactly zero, one, two, and three, the integer factors in `J`
are respectively `15,7,3,1`. Using `f_i<1` yields the weak upper bound

\[
J\le15\#\{\delta_i=0\}+7\#\{\delta_i=1\}
+3\#\{\delta_i=2\}+\#\{\delta_i=3\}
=8E_0+4E_1+2E_2+E_3.
\]

Together with the strict bound in (4)--(5), this proves (3). The
contrapositive and the established endpoint transfer prove sufficiency.
QED.

The estimate retains the overlap correctly by writing the full rotation
sum as the disjoint exposed and tail intervals before applying (2).
No independence or probabilistic distribution of the phases is assumed.

### Corollary 1.1. Improved shallow count and four-bit criterion

Put

\[
\mathsf a=\frac{233093}{9000000},\qquad
\mathsf b=\frac{21603677}{1000000},\qquad
e_*(m)=\max\{0,\lfloor\mathsf a m-\mathsf b\rfloor+1\}.
\tag{6}
\]

Every feasible loss failure has

\[
E_3>\mathsf a m-\mathsf b
=0.02589922\ldots\,m-21.603677,
\qquad E_3\ge e_*(m).
\tag{7}
\]

Indeed the left side of (3) is at most `15 E_3`. If every exposed slack
is at least four, the loss contract therefore succeeds for every `m>=835`.
The affine right side in (7) is positive at `835` and nonpositive at
`834`. This improves the prior sufficient cutoff `1098`; it does not
prove the all-four-bit hypothesis for an actual unbounded source class.

The full profile (3) is stronger than its count consequence. For example,
if there are no checkpoints with slack below three, it requires `E_3`
itself to exceed the right side of (3), fifteen times the slope in (7).

### Corollary 1.2. Actual original-target occupation intervals

Let

\[
V_v=\#\{i:p<i\le q,\quad N\le y_i<(2^{v+1}+1)N\},
\qquad 0\le v\le3.
\]

Every actual central-band survivor has

\[
8V_0+4V_1+2V_2+V_3
>\frac{233093}{600000}m-\frac{324055155}{1000000}.
\tag{8}
\]

Thus a contrary source-dependent upper bound for this weighted occupation
of `[N,3N)`, `[N,5N)`, `[N,9N)`, and `[N,17N)` would suffice.

**Proof.** If `delta_i<=v`, then `Gamma_i<2^(v+1)`. The frozen guard
calculation gives

\[
y_i<2^{v+1}(2^L+13/9+i/3)
\le 2^{v+1}(2^L+L+7/9).
\]

For `v<=3` and `L>=163`, the inequality `2^L>16L+30` implies this is
less than `(2^(v+1)+1)(2^L-1)`. The retained original-target guards give
`y_i>=N`. Therefore `E_v<=V_v` for each `v`; (8) follows from (3).
These are visits with multiplicity. The converse `V_v<=E_v` is not used
or claimed. QED.

## 3. A sharp affine separation with a charge for the return span

Let

\[
\lambda=\frac{65}{41}-\kappa>0,\qquad
\overline\lambda=\frac{11}{27265}>\lambda.
\]

### Lemma 2. Universal affine Diophantine separation

For every positive integer `D` and every integer `w`,

\[
\boxed{\quad |D\kappa-w|\ge\frac1{41}-\lambda D.
\quad}
\tag{9}
\]

Equality holds at `(D,w)=(12,19)` and `(53,84)`.

**Proof.** The exact integer-power comparisons

\[
2^{1054}<3^{665},\qquad 3^{306}<2^{485},\qquad3^{41}<2^{65}
\tag{10}
\]

give `1054/665<kappa<485/306<65/41`. In particular
`lambda<65/41-1054/665=11/27265`.

When `D*kappa-w>0`, the integer `65D-41w` is positive. Consequently

\[
D\kappa-w=\frac{65D-41w}{41}-\lambda D
\ge\frac1{41}-\lambda D.
\]

When `D*kappa-w<0`, put
`w_D=floor(1054D/665)+1`. Then `w>=w_D`. For `1<=D<=61`, exact rational
comparisons give

\[
w_D+\frac{65D}{41}-\frac{970D}{306}-\frac1{41}
\ge\frac{52}{6273}>0.
\tag{11}
\]

The minimum is at `D=41`. These 61 finite comparisons are explicit
premises, independently recomputed by `verify_occupation_span.py`.
Since `kappa<485/306`, they imply
`w-D*kappa>1/41-(65/41-kappa)D`, as required.
For `D>=62`, use `lambda>65/41-485/306=5/12546`. The right side of
(9) is then at most its strictly negative upper bound at `62`,
`-2/6273`; (9) follows from nonnegativity of the absolute value.

Finally `65D-41w=1` at `(12,19)` and `(53,84)`, and both logarithmic
differences are positive by (10)'s lower bound. The expanding-case
formula is therefore equality at both pairs. QED.

The finite certificate handles all remaining contracting cases; (9) is a
uniform statement for arbitrary return lengths, not a statement inferred
from a truncated scan.

### Sharpness of this particular affine accounting

Any affine lower bound `|D*kappa-w|>=A-BD` must hold at the two equality
pairs. If `12<=D_total/M<=53`, convex interpolation of these two necessary
constraints implies

\[
AM-BD_{\rm total}\le M/41-\lambda D_{\rm total}.
\tag{12}
\]

Thus (9) is optimal among single affine per-return lower bounds when the
only summary data are a count `M` and a mean length in this interval.
This does not assert sharpness of the eventual sign-change bound or the
existence of an actual trajectory attaining it.

## 4. More sign changes from occupation and total span

Let `p<i_1<...<i_E<=q` be all shallow checkpoints with `delta_i<=3`.
For `E>=2`, set

\[
D_h=i_{h+1}-i_h,\quad
w_h=S_{i_{h+1}}-S_{i_h},\quad
\ell_h=D_h\kappa-w_h
=\log_2(\Gamma_{i_{h+1}}/\Gamma_{i_h}).
\]

Every selected coefficient belongs to `(1,16)`, so every `ell_h` lies in
`(-4,4)` and is nonzero. Define `V` to be the number of sign changes
between consecutive `ell_h`; set `V=0` when `E<=1`. No distinct-state
assumption is made. The signs refer to coefficients, not to the additive
actual-state changes.

### Theorem 3. Span-variation inequality and forced sign changes

For `E>=2`, writing `D_total=i_E-i_1<=d-1`,

\[
\sum_{h=1}^{E-1}|\ell_h|
\ge\frac{E-1}{41}-\lambda D_{\rm total}.
\tag{13}
\]

Every actual central-band survivor, and every feasible loss failure, obeys
the rational integer lower bound

\[
\boxed{\quad
V\ge\max\left\{0,
\left\lfloor\frac{e_*(m)-1}{164}
-\frac{11(d-1)}{109060}\right\rfloor\right\}.
\quad}
\tag{14}
\]

In particular the slightly weaker all-length bound is

\[
\boxed{\quad
V\ge\max\left\{0,
\left\lfloor
\frac{16151369}{196308000000}m
-\frac{3004089041}{21812000000}
\right\rfloor\right\}.
\quad}
\tag{15}
\]

The slope in (15) is `0.00008227565...`; the prior short-return bound
has slope `2825881/115911000000`, about `0.00002437975`.

**Proof.** Sum (9) over every return to obtain (13). Partition the
nonempty return sequence into its `V+1` maximal runs of constant sign.
In each run, the logarithmic coefficient moves monotonically within
`(0,4)`, so the run's absolute variation is strictly less than four.
Hence

\[
4(V+1)>\sum_h|\ell_h|
\ge\frac{E-1}{41}-\lambda D_{\rm total}
>\frac{E-1}{41}-\overline\lambda(d-1).
\tag{16}
\]

The last strict bound uses `D_total<=d-1`, positivity of `lambda`, and
`lambda<overline_lambda`. Integer rounding gives
`V>=floor((E-1)/164-overline_lambda(d-1)/4)`; use `E>=e_*(m)` and
nonnegativity to obtain (14). If `E<=1`, then `e_*(m)<=1`, making the
displayed right side zero, so that case also holds.

For (15), use `E>mathsf a*m-mathsf b` from (7) and
`d-1<=3m/4-1` in (16). The exact coefficient and constant are

\[
\frac{\mathsf a}{164}-\frac{3\overline\lambda}{16}
=\frac{16151369}{196308000000},\qquad
\frac{\mathsf b+1}{164}-\frac{\overline\lambda}{4}
=\frac{3004089041}{21812000000}.
\]

When `E<=1`, (7) bounds `m<(mathsf b+1)/mathsf a<873`; the affine
quantity in (15) is negative throughout this range. Thus (15) also
covers the empty-return case. QED.

## 5. Transfer and remaining work

A source-dependent upper bound violating (3), (8), (14), or (15) forces
the strict loss test to succeed and excludes the entire declared
no-suffix central band. The proof charges long returns by their lengths
rather than declaring all of them unusable. It preserves arbitrary
intermediate valuations and their actual original-target guards.

No finite dictionary smoothness, bounded run count, repetition, or source
independence follows. In particular, the generic actual counterfamily in
the frozen occupation component is consistent with these restrictions;
it changes the source and need not satisfy the critical endpoint contract.
The new inequalities alone do not furnish an occupation upper bound,
an exhaustive switch-family cover, other carry bands, lower terminal
totals, other residual parameters, or a crossing within the safe budget.

## Verification

Run from the repository root:

```sh
python research_directions/switch-defect-continuation-2026-12-08/occupation/verify_occupation_span.py
```

The receipt records the three integer-power certificates, all 61 rational
comparisons, the exact constants and integer cutoffs, finite controls of
the occupation inequality and bounded-coefficient return accounting,
and SHA-256 hashes of this note, its verifier, and its frozen dependencies.
Uniform conclusions have the proofs above. No historical research suite,
Lean replay, or external peer review is claimed.
