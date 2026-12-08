# First-block variation credit and a more permissive source target

Date: 8 December 2026. Parent mathematical checkpoint:
`ce24e17e00c842717728ec060a246727d5655d84`.

## Result and scope

The initial static-barrier block has already spent part of the total
valuation budget. Charging the remaining blocks against the original
whole-cut variation budget loses a linear credit. Keeping that credit
and the exact initial-visit cancellation proves

\[
\boxed{\Delta e\le
 \lambda(d-\delta_p)+\rho_7\mathcal V
 +\frac{\mathcal W_{\le7}}{311040}+f_p A_{\delta_p},}
\tag{1}
\]

where

\[
\lambda=\frac{211}{19440},\qquad
\rho_7=\frac{28213}{2177280},\qquad
A_\ell=\frac{2^{1-\ell}}3\bigl(1-(2/3)^\ell\bigr),\qquad
\mathcal V=U_q-S_p-d.
\]

The boundary term is less than `1/(3*2^64)` in the retained family.
It is the remainder after combining first-block carry with its
variation credit; it is **not** a separate estimate of the actual
first-block carry.

The improvement is an ordinary theorem for guarded positive formal
profiles with the original coefficients, hence also for the actual
prescribed source when it satisfies those guards. It uses no additional
source-specific stopping theorem. Sharper elementary rational bounds
on `log_2(3)` then show that the still-unproved source condition

\[
\boxed{\mathcal W_{\le7}\le1500m,}
\qquad\hbox{or sufficiently}\qquad
\boxed{67B_{\le7}\le m,}
\tag{2}
\]

would contradict every retained actual feasible strict-loss failure
with `m>=147377`. Every nonbase prescribed parameter exceeds that
threshold. The preceding sufficient targets were `512m` and `196B<=m`.
This is a more permissive conditional target, **not a proved upper
bound on the prescribed-source count or weight**.

## 1. Unchanged contract and inherited block prices

Retain exactly

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,
\quad z=(3^{L+2}+13)/128,\\
y_0=z,\qquad 2^{a_{i+1}}y_{i+1}=3y_i+1,
\qquad S_i=\sum_{k=1}^i a_k,\\
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad S_p=51,\\
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad d=\lfloor3m/4\rfloor,
\quad q=p+d.
\end{gathered}
\tag{3}
\]

The shortcut clock starts at `2z`; checkpoint `y_i` has time `1+S_i`.
Set

\[
\begin{gathered}
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad\delta_i=U_i-S_i,\\
f_i=2^{-\{(L+i+2)\kappa\}},\quad
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}}=2^{\delta_i}/f_i,\\
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
e_i=\frac{2^LC_i}{3^{L+i+2}},\quad
e_{i+1}-e_i=\frac1{3\Gamma_i},\quad
\Delta e=e_{q+1}-e_{p+1}.
\end{gathered}
\tag{4}
\]

Assume positive valuations and `S_i<=U_i` through `q`. For actual
profiles these are the original-target guards in the retained range
`r>=4, n<=3L-2`. No guard at `q+1` is assumed. The carry is evaluated
using the original source coefficient and incoming cofactor; neither
is restarted at a later anchor.

For each anchor `a`, let

\[
b=\min\bigl(\min\{i>a:S_i>U_a\},q+1\bigr),\quad c=b-1,
\quad\ell=c-a,\quad x=\delta_a,\quad u=U_a-S_c,\quad\sigma=\delta_c.
\tag{5}
\]

The block contains visits `a,...,c`. Consecutive such blocks partition
`p,...,q`, including a possibly truncated last block. Its cost is
`e_b-e_a`, so no valuation or guard at `b` is needed for that cost.
Retain the original charged class and weights

\[
\mathcal C=\{B:\ell\le3,\ u+\ell\le4,\ 0\le\sigma\le5\},
\quad(w_0,\ldots,w_5)=(100304,79648,58048,44592,20652,12821),
\]
\[
\mathcal W_{\le7}=\sum_{B\in\mathcal C,\ x\le7}w_\sigma,
\qquad B_{\le7}=|\{B\in\mathcal C:x\le7\}|.
\tag{6}
\]

These are the same original blocks as in the parent component, selected
by **anchor** slack. They are not counts of all shallow visits.

The [original renewal proof](../../post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md)
gives the sharp entry budget

\[
e_b-e_a\le f_a\left(\frac{2^{-x}}3+A_\ell2^{-u}\right).
\tag{7}
\]

The [bounded-entry proof](../../bounded-entry-carry-2026-12-08/arithmetic/WEIGHTED_DEEP_ENTRY_AND_BOUNDED_VOCABULARY.md),
Lemma 3 and Theorem 4, gives the following per-block prices:

* every block outside `C` is cheap at rate `lambda` per visit;
* a charged block with `x<=7` costs at most
  `lambda*(ell+1)+w_sigma/311040`;
* a charged block with `x>=8` costs at most
  `lambda*(ell+1)+rho_7*(x-sigma)`.

In the third case `x-sigma>0`. Positive internal net slack drops over
disjoint blocks are at most the downward slack variation over their
internal transitions. The constants in (7) and these block prices are
inherited; the present contribution is the first-block accounting below.

## 2. Initial slack and the first complete block

The exact integer inequalities

\[
3^{53}>2^{84},\qquad 3^{41}<2^{65}
\tag{8}
\]

give `84/53<kappa<65/41`. Since `L>=163`,

\[
\delta_p=\lfloor(L+18)\kappa\rfloor-L-58
>\frac{31L-1615}{53}\ge\frac{3438}{53}>64.
\tag{9}
\]

Thus `delta_p>=65`, and the first block cannot contribute to
`W_(<=7)`. The relation `m+16=floor(17L/8)` implies

\[
\frac{8(m+16)}{17}\le L<\frac{8(m+17)}{17}.
\tag{10}
\]

The upper bound on kappa gives

\[
\delta_p<\frac{24L-1208}{41}
<\frac{192m}{697}-\frac{1016}{41}.
\tag{11}
\]

Since `d>=3m/4-1`,

\[
d-\delta_p>\frac{1323m}{2788}+\frac{975}{41}>1.
\tag{12}
\]

Write `delta=delta_p` and let

\[
\tau=\min\{i>p:S_i>U_p\},\quad
\ell_0=\tau-p-1,\quad u_0=U_p-S_{\tau-1}.
\tag{13}
\]

Positive valuations imply `tau<=p+delta+1<q`. In particular, this
first stop is complete and guarded using only the given guards through
`q`. We have `0<=ell_0<=delta` and `u_0>=0`.

Subtract the exact initial visit `f_p*2^(-delta)/3` from (7), before
doing any relaxation. This gives

\[
e_\tau-e_{p+1}\le f_p A_{\ell_0}2^{-u_0}.
\tag{14}
\]

For `ell_0=0` both sides are zero, as required. There will be no
additional initial-visit subtraction after this identity has been used.

## 3. Remaining variation and a convex endpoint budget

### Lemma 1. Variation after the first stop

The sum of positive internal slack drops of the blocks beginning at or
after `tau` is at most

\[
\mathcal V_\tau=U_q-S_\tau-(q-\tau)
\le\mathcal V-\delta+\ell_0.
\tag{15}
\]

**Proof.** Put `w_i=U_i-U_(i-1)`, so `w_i` is one or two. The
downward variation between `tau` and `q` satisfies

\[
\sum_{i=\tau+1}^q(a_i-w_i)_+
\le\sum_{i=\tau+1}^q(a_i-1)
=S_q-S_\tau-(q-\tau)\le\mathcal V_\tau.
\]

Internal transitions of different blocks are disjoint. Moreover the
crossing inequality `S_tau>=S_p+delta+1` and
`tau=p+ell_0+1` give the last comparison in (15). No transition
after `q` is used. QED.

### Lemma 2. Endpoint domination for the first-block budget

Let

\[
c=\rho_7-\lambda=\frac{509}{241920}>0.
\]

For every integer `delta>=54`, every `0<f<=1`, and every integer
`0<=ell<=delta`,

\[
\boxed{f A_\ell+c\ell\le f A_\delta+c\delta.}
\tag{16}
\]

**Proof.** We have `A_0=0`, `A_1=1/9`, `A_2=5/54`, and

\[
A_{\ell+2}-2A_{\ell+1}+A_\ell
=\frac{2^{-\ell}}6-\frac8{3^{\ell+3}}>0\qquad(\ell\ge2).
\tag{17}
\]

For the positivity, after factoring `2^(-ell)`, the bracket is
`1/6-(8/27)*(2/3)^ell`; at `ell=2` it is `17/486>0`
and then increases. Thus `f*A_ell+c*ell` is a convex sequence for
`ell>=2`, so its maximum on `2,...,delta` is at two or delta.
The delta endpoint also dominates zero, one, and two: `A_delta>0`,
and at the smallest delta,

\[
c(54-1)-\frac19=\frac{97}{241920}>0,\qquad
c(54-2)-\frac5{54}=\frac{113}{6720}>0.
\tag{18}
\]

Both comparisons only improve with delta, and multiplying `A_1`
or `A_2` by `f<=1` cannot reverse them. QED.

### Theorem 3. The first-block credit ledger

Under the unchanged guarded contract (3)--(6), inequality (1) holds.
In particular,

\[
0<f_p A_{\delta_p}<\frac1{3\,2^{64}}<2^{-16}.
\tag{19}
\]

**Proof.** After the first block there are exactly
`q-tau+1=d-ell_0` visits. Apply the inherited cheap, bounded-anchor,
and deep-entry prices to these remaining blocks, including any truncated
last block. Their bounded-anchor sum is exactly `W_(<=7)` because the
removed first block has anchor slack at least 65. Lemma 1 gives

\[
e_{q+1}-e_\tau\le
 \lambda(d-\ell_0)+\frac{\mathcal W_{\le7}}{311040}
 +\rho_7(\mathcal V-\delta+\ell_0).
\]

Add (14), use `2^(-u_0)<=1`, and collect terms to obtain

\[
\Delta e\le\lambda d+\rho_7(\mathcal V-\delta)
 +\frac{\mathcal W_{\le7}}{311040}
 +\bigl[f_p A_{\ell_0}+c\ell_0\bigr].
\tag{20}
\]

Lemma 2 applies because `delta>=65`. Replacing the bracket by
`f_p*A_delta+c*delta` proves (1). Finally
`A_delta<(2/3)*2^(-delta)` and `f_p<1` prove (19). QED.

This is a boundary-credit argument: the first-block carry and the
remaining variation budget are optimized together. It does not claim
`e_tau-e_(p+1)<=f_p*A_delta` by itself, which is generally false.
It also does not replace fixed terminal weights by actual carry excess.
The original six weights and the original partition are unchanged.

For comparison, the old hybrid right side minus the new one is

\[
\lambda(\delta_p+1)-f_p\phi_{\delta_p},\qquad
\phi_\ell=2^{-\ell}-\frac2{3^{\ell+1}}.
\tag{21}
\]

This is positive for `delta_p>=65` and has a linear term in the
initial slack. In particular, the improvement does not come merely
from rounding a numerical coefficient in the previous whole-cut bound.

## 4. A new sufficient source count

### Lemma 4. Sharper rational envelopes

In the retained horizon,

\[
\delta_p>\frac{248m-23487}{901},\qquad
\mathcal V<\frac{498m}{697}-\frac{1016}{41}.
\tag{22}
\]

**Proof.** Insert the lower bound on `L` in (10) into (9) for the
first inequality. For the second, the upper comparison in (8) gives

\[
\mathcal V
=\lfloor(L+d+18)\kappa\rfloor-L-58-d
<\frac{24(L+d)-1208}{41}.
\]

Use `L<8(m+17)/17` and `d<=3m/4`. QED.

### Corollary 4.1. A conditional contradiction at weight `1500m`

Retain the complete actual feasible strict-loss hypotheses, including
the critical total and the `k=9` no-suffix central endpoint contract
from the [interrupted-envelope component](../../switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md).
These include `m>=64`, `s-51-m>=36`, `s=U_n`, `Gamma_0>1`,
and the retained original-target guards. With that component's
unchanged `A,Lambda,Gamma,x`, put `a=1+Lambda`,
`c_endpoint=62*Gamma/3`, and `W_endpoint=A-c_endpoint-a>0`.
The endpoint is odd, not divisible by three, at least `N`, and obeys

\[
a+W_{\rm endpoint}/3\le Y-\Lambda x
\le a+2W_{\rm endpoint}/3.
\tag{23}
\]

No retained actual feasible strict-loss failure with `m>=147377` can
also satisfy `W_(<=7)<=1500m`. The stronger condition `67B_(<=7)<=m`
suffices as well. Every nonbase prescribed parameter meets the size
condition; the base retains its separately established descent.

**Proof.** The inherited necessary carry lower bound is

\[
\Delta e>\frac{34703m-12194703}{1800000}.
\tag{24}
\]

Use (1), (19), (22), `d<=3m/4`, and the additional weight premise.
The upper envelope becomes

\[
\Delta e<
\left(\frac{115910603}{8043090048}+\frac{1500}{311040}\right)m
-\frac{383724433}{10053862560}+\frac1{65536}.
\tag{25}
\]

Subtracting this from the lower envelope in (24) gives

\[
G(m)=\frac{1148921069}{25134656400000}m
-\frac{86694001834810453}{12868944076800000}.
\tag{26}
\]

Its slope is positive and

\[
G(147377)=\frac{162842828203}{12868944076800000}>0,
\qquad
G(147376)=-\frac{1134412691}{34317184204800}<0.
\tag{27}
\]

Thus the stated threshold suffices for this rational envelope. The
comparison parameter `r=12` already gives `L=1062883` and `m=2258610`;
every nonbase prescribed `r=4+2^54*j` is larger. No nonbase source
trajectory is needed for this size comparison. Finally

\[
\frac{100304}{67}=1500-\frac{196}{67}<1500,
\]

so `67B_(<=7)<=m` implies the weight premise. QED.

The asymptotic allowance from this envelope, before rounding it down
to the clean target 1500, is

\[
311040\left(\frac{34703}{1800000}
-\frac{115910603}{8043090048}\right)
=\frac{244723154638}{161616875}>1514.
\tag{28}
\]

The stated result concerns the particular feasible strict-loss
comparison. It neither asserts `Delta e<=m/60` nor removes the future
critical-total and endpoint hypotheses. A guarded prefix by itself
does not satisfy those future hypotheses.

## 5. Checks, limitations, and next obligation

The new [checker](verify_first_block_credit.py) uses exact integer and
rational arithmetic. Its [receipt](validation.json) binds this proof,
the report fragment, checker, and frozen source inputs by SHA-256.
It checks the rational comparisons and threshold, the first-stop
telescoping with empty and long first blocks, later variation and
truncated last blocks, and sharp formal first-block budgets. It tests
the base source only on guarded cuts after its first stop, through
checkpoint 215. These cuts are not the base's declared full `q`.

Negative controls show why an initial visit must be canceled exactly
once, why the endpoint lemma cannot simply be extended to `delta=53`,
and why the contracted boundary cannot be asserted as a separate
first-block carry bound. A guarded formal continuation retains many
charged blocks despite the new ledger, so the conditional weight
premise is not supplied by this argument.

The uniform proof is the ordinary argument above, not an extrapolation
of these finite checks. No historical suite, Lean replay, nonbase
source trajectory, new external theorem, or external peer review is
claimed. The remaining task is a theorem connecting the prescribed
source or its full future endpoint information to
`W_(<=7)<=1500m` (or a sufficiently strong replacement). The ledger
alone does not give such a source count or a proof of Collatz.
