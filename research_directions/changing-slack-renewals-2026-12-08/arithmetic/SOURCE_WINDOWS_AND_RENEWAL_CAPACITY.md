# Source prehistory, renewal dictionaries, and two-sided capacity

Date: 8 December 2026. Reconstructed after workspace rollback from the
conversation's ordinary derivations and the preserved published inputs.
Baseline: merged PR #34, `e731a87a42f0c29361c10958a13299b836807c8e`.
The lost local snapshot `61b44857a0f48291e390d610b0877e582c88dbf0`
was not recovered byte for byte. This version has fresh source files,
review, and finite-control receipts; its checks do not reuse the lost
version's announced assertion counts.

## 1. Fixed contract and conclusions

Retain

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]
\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad S_p=51,
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d.
\]

The odd checkpoints satisfy `y_0=z` and
`2^(a_(i+1))*y_(i+1)=3*y_i+1`; `S_i` is the cumulative valuation.
The shortcut clock begins at **2z**, so `y_i` is at time `1+S_i`.
The original descent target is **N**, not z. Use

\[
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad\delta_i=U_i-S_i,\quad f_i=2^{-\{(L+i+2)\kappa\}},
\]
\[
\Gamma_i=2^{\delta_i}/f_i,\quad
y_i=\Gamma_i(2^L+e_i),\quad
e_{i+1}-e_i=1/(3\Gamma_i).
\]

All actual-state statements below assume actual original-target guards
through the last selected index, at most q. The inherited guard/barrier
equivalence is used only in its retained range `r>=4`, `n<=3L-2`.
The actual distinctness theorem is inherited from
[ORDER_RIGIDITY_AND_RETURNS.md](../../source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md),
with its existing Rhin attribution and original-source access limitation.
We do not infer an actual future critical total or endpoint from a
guarded prefix. All full feasibility, endpoint arithmetic, and no-suffix
central-band hypotheses remain necessary for a loss-failure contradiction.

The new conclusions are an exact prehistory from N to z, a globally
injective past-word dictionary for the original expensive renewal
terminals, and a two-sided CRT capacity interface. Neither the dictionary
size nor the capacity needed for the prescribed source is bounded here.
Fixed-cylinder counts remain distinct from a statement about the moving
horizon of one ordinary parameter.

## 2. The Mersenne source has a usable actual prehistory

### Theorem 1. Exact prehistory

The odd trajectory from N to z has valuation word

\[
\boxed{Q=(\underbrace{1,\ldots,1}_{L-1},2,3,3).}
\tag{1}
\]

It has length `L+2` and total valuation `L+7`. Its consecutive states
are

\[
3^h2^{L-h}-1\quad(0\le h\le L-1),\qquad
\frac{3^L-1}{2},\qquad
\frac{3^{L+1}-1}{16},\qquad z.
\tag{2}
\]

**Proof.** For `0<=h<=L-2`, applying `3x+1` to the first expression
in (2) gives `2*(3^(h+1)*2^(L-h-1)-1)`, whose cofactor is odd.
At `h=L-1`, the numerator is `2*(3^L-1)`; L is odd, so its
valuation is two. The next numerator is `(3^(L+1)-1)/2`. Since r is
even, `3^r=1 mod8`, hence `v2(L+1)=v2(2*(3^r+1))=2`.
The elementary even-exponent identity
`v2(3^v-1)=2+v2(v)` gives valuation three for this numerator.

Finally `r=4 mod32`, so `3^r=17 mod32`, and
`L+2=2*3^r+3=37 mod64`. The order of three modulo 256 divides 64,
and `3^37=115 mod256`. Thus `3^(L+2)+13=128 mod256` has valuation
seven. Dividing by the preceding denominator 16 gives the last
valuation three and the endpoint z. Every state is a positive odd
integer. The length and total in (1) are immediate. QED.

For word bookkeeping only, one may denote these earlier states by
`y_(-(L+2))=N,...,y_0=z`. This is **not** an extension of the formulas
for `S_i`, `U_i`, `Gamma_i`, or the shortcut clock to negative indices.
All later calculations retain the original zero at z and target N.

## 3. One dictionary includes all expensive renewal terminals

Use the original static-barrier partition of visits `p,...,q`. A block
anchored at a ends at `c=b-1`, where

\[
b=\min(\min\{i>a:S_i>U_a\},q+1),\quad
\ell=c-a,\quad u=U_a-S_c\ge0.
\]

The original expensive set is
`E={blocks:ell<=3 and u+ell<=4}`, and `B_*=|E|`.
The last block needs no guard at q+1. See the preserved
[terminal-depth proof](../../renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md).

### Lemma 2. All E terminals have slack at most six

For every block in E, `0<=delta_c<=6`.

**Proof.** Put `h=U_c-U_a`. Then `delta_c=h+u`, and
`h<=ceil(ell*kappa)`. For `ell=0,1,2,3`, the bounds
`ceil(ell*kappa)+4-ell` are respectively `4,5,6,6`.
The exact inequalities `3^2>2^3`, `3^2<2^4`, and `3^3<2^5`
justify the small integer ceilings. Nonnegativity follows from the
guard at c. QED.

Let `E_*=1+n/3`. On any such guarded prefix the preserved carry-height
bound gives `0<e_i<E_*<L+1`. All states whose slack lies in
`{0,...,D}` lie in the single open interval

\[
I_D=(2^L,\ 2^{D+1}(2^L+E_*)),\qquad
V_D=(2^{D+1}-1)2^L+2^{D+1}E_*.
\tag{3}
\]

For D=5 or 6 and L>=163,

\[
V_D<2^{L+D+1},\qquad
k_D=\left\lceil\frac{12(L+D)}{19}\right\rceil\le L+2,
\qquad 2\cdot3^{k_D}>V_D.
\tag{4}
\]

Indeed `2^(D+1)*(L+1)<2^L`, first checked at L=163 and propagated
by `2(L+1)>L+2`. Also `3^12>2^19` gives
`3^k_D>2^(L+D)`, while `12(L+D)<=19(L+2)` proves the length bound.

### Theorem 3. Global past-word injection, including early terminals

Assign to every terminal c of E its preceding `k_6` valuations in the
actual concatenation Q followed by the source trajectory. These words
are pairwise distinct. Consequently their dictionary has exactly B_*
members.

**Proof.** Theorem 1 and `k_6<=L+2` provide a full past word even at
the earliest terminal c=p; no early endpoints are dropped or assigned
a different future tag. If two actual occurrences of the same k-word
end at odd states Y and Y', its affine identity gives
`3^k | (Y-Y')`. Oddness adds the factor two. Thus
`2*3^k | (Y-Y')`. Both endpoints lie in the same interval I_6, of
width less than `2*3^k`. They would coincide, contradicting the
inherited distinctness of guarded actual states through q. QED.

This is a single injection across all levels zero through six, not
seven independent dictionaries. Its exact cardinality is not an upper
bound of the required size.

### Corollary 3.1. The weighted source target is a weighted dictionary

Let `R_sigma` count the original E terminals at level sigma for
`sigma=0,...,5`. Their `k_5`-past words are globally distinct. If
`D_sigma` counts the words assigned to level sigma, then

\[
D_\sigma=R_\sigma,\qquad
\mathcal W=\sum_{\sigma=0}^5w_\sigma D_\sigma,
\quad w=(100304,79648,58048,44592,20652,12821).
\tag{5}
\]

**Proof.** Repeat Theorem 3 in the combined interval I_5. QED.

In particular, if the **unproved** source estimate
`29*sum(D_sigma)<=m` held, the preserved direct m/29 comparison would
contradict a retained feasible strict-loss failure for `m>=356538`.
The same comparison works because `W<=100304*sum(D_sigma)`; E blocks
at level six already have no excess charge. All nonbase certified
parameters meet the threshold. Alternatively the weighted budgets
`W<=2652m-3376` or `W<=3400m` have their previously proved sufficient
consequences and size thresholds. No dictionary estimate is supplied
merely by identifying the words that must be counted.

## 4. Exact two-sided cells and finite interval capacity

For a positive word A of length k and total u, define its ordered
numerator by `B(empty)=0` and
`B(Aa)=3*B(A)+2^u`. The affine identity for a past occurrence ending
at Y is

\[
2^uY=3^kX+B(A).
\]

Let F be a future word of length h, total v, and numerator B(F).
Empty words are allowed, with length and total zero.

### Theorem 4. A two-sided word cell is one CRT class

Every actual odd center Y having past A and future F satisfies

\[
\boxed{
Y\equiv B(A)2^{-u}\pmod{3^k},\qquad
Y\equiv(2^v-B(F))3^{-h}\pmod{2^{v+1}}.}
\tag{6}
\]

These congruences define one class modulo

\[
\boxed{M(A,F)=3^k2^{v+1}.}
\tag{7}
\]

Every sufficiently large positive representative of that class realizes
these two words as actual positive odd trajectory segments. This last
statement concerns **generic centers**, not the prescribed source family.

**Proof.** The past affine identity yields the ternary congruence.
The future identity `2^v Z=3^hY+B(F)` and terminal oddness of Z yield
the dyadic congruence, including its extra bit. The moduli are coprime,
so the Chinese remainder theorem gives one class modulo (7).

Conversely, the past congruence makes
`X=(2^uY-B(A))/3^k` integral and, for sufficiently large Y, positive.
It is odd: for a nonempty A, B(A) is odd and u>=1; for an empty A,
X=Y. The future congruence makes its terminal quotient odd. The
complete-word terminal-oddness criterion then supplies all exact
intermediate valuations, backwards for A and forwards for F.
All intermediate states are positive for sufficiently large Y.
This establishes generic realizability without any assertion about N,
the prescribed j, guards, the final total, or the central band. QED.

The terminal bit is essential. Reducing the future modulus to `2^v`
merges centers whose final quotient has opposite parity and can change
the exact last valuation.

### Corollary 4.1. Capacity of a specified interval cover

A two-sided cell restricted to an open real interval of width V contains
at most `ceil(V/M(A,F))` distinct integer centers. More generally,
suppose that every selected actual terminal at level sigma is covered
by one of a finite collection of such interval cells indexed by C_sigma.
Let their widths and moduli be `V_C,M_C`. Then

\[
\boxed{
\mathcal W\le
\sum_{\sigma=0}^5w_\sigma
\sum_{C\in\mathcal C_\sigma}\left\lceil\frac{V_C}{M_C}\right\rceil.}
\tag{8}
\]

**Proof.** If a residue class supplies t distinct centers in an open
interval, its extreme centers are separated by at least `(t-1)M<V`.
Therefore `t<=ceil(V/M)`, including when V/M is an integer. Actual
states are distinct, so summing capacities bounds their count;
overlapping cells only increase the right side. Weight by (5). QED.

Thus an appropriately small **proved source cover** would supply the
required carry upper estimate. Constructing that cover is the missing
step. Unrestricted generic cells are not source exclusions, and a
short local alphabet alone does not bound the number of long cells.

## 5. Source refinements are nested, not independent events

The frozen source isometry is

\[
v_2(z_j-z_{j'})=52+v_2(j-j').
\tag{9}
\]

It is proved in
[SOURCE_PRECISION_AND_LONG_WINDOWS.md](../../source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md).
That source also proves that every fixed complete positive word W
extending P, of total S_i, specifies exactly one parameter class
`j=J+2^K t`, with `K=S_i-51`. This precision includes terminal oddness.

### Theorem 5. Exact refinement of one fixed prefix cylinder

For distinct ordinary parameters in that class,

\[
v_2(y_i(j)-y_i(j'))=1+v_2(t-t').
\tag{10}
\]

For every fixed v, the map from `t mod2^v` to the odd residues of y_i
modulo `2^(v+1)` is a bijection. Therefore a fixed future word F of
total v selects exactly one refinement modulo `2^(K+v)` in j.

**Proof.** Subtract the affine formulas for the fixed prefix W:
`y_i(j)-y_i(j')=3^i(z_j-z_j')/2^S_i`. Apply (9) and
`v2(j-j')=K+v2(t-t')` to obtain (10). It gives well-definedness and
injection on finite residue sets of equal size, hence bijection.
The future word selects one odd residue with the full modulus from
(6), giving the claimed unique refinement. QED.

If a past word A is a fixed suffix of W, its ternary condition in (6)
already holds throughout that prefix cylinder. It does not multiply
the parameter count by an additional factor `3^(-k)`. A separately
proved common prehistory suffix may also be used, but its length and
word must actually be fixed. The words of lengths `k_5(L)` and `k_6(L)`
in Theorem 3 have parameter-dependent lengths: their complete prehistory
cannot be silently treated as one fixed word over the cylinder.

### Corollary 5.1. Several complete prefix conditions

Compatible complete prefix conditions on the same trajectory are nested.
If their parameter depths are K_1,...,K_s, their joint condition is
one class at depth `max(K_1,...,K_s)`, or is empty if incompatible.
For any fixed full period modulo `2^B` with B at least that maximum,
the number of compatible parameter residues is exactly
`2^(B-max(K_i))`, not a product of the separate counts.

**Proof.** Complete prefixes of one trajectory either extend one
another or disagree. Their exact parameter classes have power-of-two
moduli; compatible classes intersect in the smallest class, whose depth
is the maximum. Count its representatives in the stated finite period.
QED.

These facts supply exact cylinder arithmetic, not a frequency law for
one ordinary j at its moving L, q, renewal terminals, or word lengths.
The needed weighted source capacity remains unproved.

## 6. Verification and dependencies

The fresh [driver](verify_source_windows.py) tests the base prehistory,
finite modular versions of its congruences, both strip bounds, generic
two-sided actual cylinders, strict open-interval capacity, nested source
refinements, and all guarded base-prefix renewal cuts. The base is the
only full prescribed source materialized. Small nonbase parameter
controls evaluate fixed finite modular precision, not a moving-horizon
trajectory. The [receipt](validation.json) records actual assertion
counts and hashes. Finite controls support the calculations; the written
ordinary proofs establish their uniform statements.

No new external theorem, historical suite replay, Lean verification, or
external peer review is claimed. Inherited actual distinctness, source
isometry, guard equivalence, and terminal-depth prices retain their
published provenance and scope.
