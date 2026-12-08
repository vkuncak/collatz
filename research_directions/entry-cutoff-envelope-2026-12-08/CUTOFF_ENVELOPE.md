# An exact first-block envelope for general entry cutoffs

Date: 8 December 2026. This continues the source-bit-forcing checkpoint.
The source-count conclusions below are sufficient conditions, not proved
bounds on the prescribed source.

## 1. Retained contract

Use exactly the source, target, clock, fixed prefix, horizon, exposed cut,
original renewal partition and six weights in
[the first-block credit](../source-bit-forcing-2026-12-08/dynamics/FIRST_BLOCK_VARIATION_CREDIT.md).
In particular

\[
r=4+2^{54}j,\quad L=2\cdot3^r+1,\quad z=(3^{L+2}+13)/128,
\quad N=2^L-1,
\]
\[
p=16,\quad S_p=51,\quad n=\lfloor17L/8\rfloor,
\quad m=n-p,\quad d=\lfloor3m/4\rfloor,\quad q=p+d.
\]

The shortcut clock begins at 2z, so odd checkpoint y_i has time 1+S_i.
Let kappa=log_2(3), U_i=floor((L+i+2)kappa)-L-7,
delta_i=U_i-S_i, theta_i={(L+i+2)kappa}, f_i=2^(-theta_i),
Gamma_i=2^(delta_i)/f_i and Delta_e=e_(q+1)-e_(p+1).
The carry increment remains 1/(3Gamma_i). We assume positive valuations
and guards S_i<=U_i through q, within the inherited original-target
guard/barrier equivalence range. No guard at q+1 is assumed.

Write delta=delta_p, f=f_p and

\[
\lambda=\frac{211}{19440},\quad
\mathcal V=U_q-S_p-d,\quad
A_\ell=\frac23(2^{-\ell}-3^{-\ell}),\quad
\rho_D=\frac1D\left(\frac{869}{9720}+\frac1{3\,2^{D+1}}\right),
\quad c_D=\rho_D-\lambda.
\tag{1}
\]

Here D is an integer satisfying 7<=D<delta. The first-block proof supplies
delta>=65 and the existence of its complete, guarded stop tau<q. For an
original static-barrier block with anchor a, terminal c, internal length
ell=c-a, undershoot u=U_a-S_c, entry x=delta_a and terminal level
sigma=delta_c, the charged class is unchanged:

\[
\mathcal C=\{\ell\le3,\ u+\ell\le4,\ 0\le\sigma\le5\},
\qquad
(w_0,\ldots,w_5)=(100304,79648,58048,44592,20652,12821).
\]

W_(<=D) sums these weights over original charged blocks whose entry x<=D;
B_(<=D) counts those blocks. The cutoff is on the anchor, not the terminal
level, and the original partition is never restarted or changed.

## 2. The exact two-endpoint maximum

### Lemma 1. Optimizing the remaining first-block term

For any integer D>=7, delta>=2 and any 1/2<=f<=1, define

\[
g_D(\ell)=fA_\ell+c_D\ell\qquad(0\le\ell\le\delta).
\]

Then

\[
\boxed{\max_{0\le\ell\le\delta}g_D(\ell)
 =\max\{f/9+c_D,\ fA_\delta+c_D\delta\}.}
\tag{2}
\]

**Proof.** The positive sequence rho_D decreases with D, hence
-lambda<c_D<=c_7=509/241920<1/108.
We have A_0=0, A_1=1/9 and A_2=5/54. Therefore

\[
g_D(1)>1/18-\lambda>0=g_D(0),\qquad
 g_D(1)-g_D(2)=f/54-c_D\ge1/108-c_7>0.
\]

For ell>=2 the exact second difference is

\[
A_{\ell+2}-2A_{\ell+1}+A_\ell
 =2^{-\ell}/6-8/3^{\ell+3}>0.
\]

Thus g_D is convex on 2,...,delta and its maximum there occurs at2
or delta. The first two strict comparisons leave exactly the two
possibilities in (2). QED.

### Theorem 2. General-cutoff first-block ledger

Under the retained guarded contract and 7<=D<delta,

\[
\boxed{\Delta e\le\lambda d+\rho_D(\mathcal V-\delta)
 +\frac{\mathcal W_{\le D}}{311040}
 +\max\{f/9+c_D,\ fA_\delta+c_D\delta\}.}
\tag{3}
\]

**Proof.** Let ell_0=tau-p-1 and u_0=U_p-S_(tau-1).
The exact initial-visit cancellation from the previous checkpoint gives

\[
e_\tau-e_{p+1}\le fA_{\ell_0}2^{-u_0},\qquad
0\le\ell_0\le\delta.
\]

The remaining blocks have d-ell_0 visits. Their positive internal net
slack drops sum to at most

\[
U_q-S_\tau-(q-\tau)\le\mathcal V-\delta+\ell_0.
\]

The inherited deep-entry price applies at every D>=7, so those blocks
cost at most lambda(d-ell_0)+W_(<=D)/311040+
 rho_D(V-delta+ell_0). The removed first block has anchor delta>D,
so it does not contribute to W_(<=D). This is also valid for a truncated
last block and uses no transition or guard after q.

Add the initial contribution, use 2^(-u_0)<=1, and collect the
ell_0-dependent terms. Lemma 1 bounds them by (2), proving (3). QED.

The maximum in (2) is an exact scalar optimization. The resulting ledger
is an upper bound and is not asserted to be attained by a complete
prescribed-source trajectory.

At D=7, delta>=54 makes the second endpoint larger, recovering the
preceding first-block credit. At D=8,

\[
c_8=401/995328>0;
\]

delta>=277 is a sufficient condition for the same endpoint, since
c_8(277-1)>1/9. At D>=9, the optimizing endpoint changes permanently.
Applying the D=7 formula unchanged to those cutoffs is invalid.

### Corollary 2.1. The short endpoint for D>=9

If 9<=D<delta, then

\[
\boxed{\Delta e\le\lambda d+\rho_D(\mathcal V-\delta)
 +\frac{\mathcal W_{\le D}}{311040}+f/9+c_D.}
\tag{4}
\]

**Proof.** rho_9=111637/11197440<lambda, so c_D<0 for every D>=9.
The sequence A_ell strictly decreases for ell>=1:

\[
A_{\ell+1}-A_\ell=-2^{-\ell}/3+4\,3^{-\ell}/9<0,
\]

because(2/3)^ell<=2/3<3/4. Thus g_D(ell)<g_D(1) for every ell>1.
Equation (2) selects the first endpoint. QED.

## 3. Keeping the common fractional phase

The original phase ties V-delta to f. It should not be relaxed as three
independent quantities.

### Lemma 3. Phase compensation

For9<=D<delta,

\[
\boxed{\Delta e\le
 [\lambda+\rho_D(\kappa-1)]d
 +\frac{\mathcal W_{\le D}}{311040}
 +\frac19+\rho_D-\lambda.}
\tag{5}
\]

**Proof.** The exact floor identity is

\[
\mathcal V-\delta=U_q-U_p-d
 =(\kappa-1)d+\theta_p-\theta_q.
\]

Since 0<rho_D<=rho_9<1/18, the function
rho_D theta+2^(-theta)/9 is convex on [0,1]. Its maximum is at an
endpoint; the endpoint values are 1/9 and rho_D+1/18<=1/9.
Consequently

\[
\rho_D\theta_p+f_p/9\le1/9,\qquad-\rho_D\theta_q\le0.
\]

Insert both inequalities into (4). QED.

This uses the actual shared rotation phase of the coefficients. It is
also valid for formal positive profiles with those original coefficients.
It is not a new restriction on the source inverse residue or block count.

## 4. A depth-nine source condition

### Corollary 4.1. Conditional contradiction at weight 2100m

Assume the complete retained actual feasible strict-loss contract of
[the first-block proof](../source-bit-forcing-2026-12-08/dynamics/FIRST_BLOCK_VARIATION_CREDIT.md),
Corollary 4.1. In particular the critical total and k=9 no-suffix central
endpoint condition are required in addition to the guards through q.
Then

\[
\boxed{\mathcal W_{\le9}\le2100m}
\quad\text{or sufficiently}\quad
\boxed{48 B_{\le9}\le m}
\tag{6}
\]

would exclude every such failure with m>=658614. Every nonbase prescribed
parameter exceeds that threshold. Neither source condition in (6) is proved.

**Proof.** The retained delta>=65 permits D=9. The exact constants are

\[
\rho_9=\frac{111637}{11197440},\qquad
c_9=-\frac{9899}{11197440},\qquad
\frac19+c_9=\frac{1234261}{11197440}.
\]

Use kappa<65/41 and d<=3m/4 in (5). With the weight premise,

\[
\Delta e<
 \left(\frac{319261}{25505280}+\frac{2100}{311040}\right)m
 +\frac{1234261}{11197440}.
\tag{7}
\]

The inherited necessary lower bound is

\[
\Delta e>\frac{34703m-12194703}{1800000}.
\]

The lower envelope minus the upper envelope in (7) equals

\[
G_9(m)=\frac{166643}{15940800000}m
       -\frac{48184418389}{6998400000}.
\tag{8}
\]

Its slope is positive, and

\[
G_9(658614)=\frac{276487}{286934400000}>0,\qquad
G_9(658613)=-\frac{2723087}{286934400000}<0.
\]

All nonbase parameters exceed the threshold, since r=12 already gives
m=2258610 and the first nonbase r is 4+2^54. The separately established
base descent is retained. Finally W_(<=9)<=100304 B_(<=9), and
100304/48=6269/3<2100, proving the count implication. QED.

The asymptotic weighted allowance of this envelope before choosing 2100
is 107791643/51250>2103. The bound 2100m is chosen for a simple statement;
it is not an estimate established for the source.

The D=7 and D=9 premises concern different anchor classes. Since
W_(<=9)>=W_(<=7), raising the allowance from 1500 to 2100 does not make
one hypothesis a pointwise weakening of the other. Either proved source
condition would suffice for its own ledger. The exact phase-dependent
formula (3) allows other cutoff choices without selecting a universally
optimal cutoff in advance.

## 5. The arithmetic task retains the whole word

At cutoff D=9, an internal charged word has length at most three and
positive total at most nine. Its coarse vocabulary therefore has at most

\[
\sum_{\ell=0}^{3}\binom9\ell=130
\]

words. When the crossing at b is guarded, its valuation is at most seven:
S_b-S_c<=U_b-S_c=sigma+(U_b-U_c)<=5+2.
Thus at most 910 complete words and total valuation at most 16 suffice.
The final crossing at q+1 is not covered without its own guard.

The inherited inverse-depth bound gives

\[
K=S_a-51\ge(L-2D-59)/2=3^r-38
\qquad(D=9),
\]

which is greater than bit_length(j) for every nonbase prescribed parameter.
The previous checkpoint's common-slope theorem applies to these 16-bit
extensions because its uniform precision is 55 bits. These consequences
supply a finite local dictionary with exact inverse lifts; they do not
bound long concatenations or prove (6).

A source theorem may be restricted to actual q-prefixes whose actual
continuation satisfies the full retained feasible endpoint contract. The exact final-block identity
W_(<=9)=C_q^(9)+w_tail^(9) then gives the needed threshold without a
maximum-weight reserve. Requiring a high bit at every earlier overweight
prefix, regardless of whether its actual continuation survives to q, is
stronger. The accompanying next-source note records these quantifiers.

## 6. Verification scope

The accompanying exact checker tests the scalar maximum on both sides of
its switch, the D9 endpoint reversal, original-phase guarded profiles,
truncated final blocks, the contradiction constants, and the finite
vocabulary. Its negative controls reject extrapolation of the D7 endpoint
formula and the equally invalid universal choice of the short endpoint.
The frozen first-block component separately supplies a guarded formal
profile with L=163, m=330 and W_(<=7)=11469312; consequently its
W_(<=9)>=W_(<=7)>2100m as well. That inherited obstruction, not a new
trajectory test here, shows why guards alone do not imply the source count.
Only the actual base source is fully materialized; formal phase profiles
and finite modular source calculations are separately labelled.

Uniform statements rest on the ordinary proofs above. The component adds
no historical-suite or Lean replay, no nonbase full trajectory, no new
external theorem, and no external peer review. Other bands, totals,
source parameters and universal coverage remain open even if (6) is proved.
