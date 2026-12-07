# Effective odd-run bounds for every actual canonical prefix

## Scope relative to earlier results

The repository already proves an unconditional `Ω(r/log r)` lower bound for constant parity runs in the first `3^r−3` tail bits: see `collatz_ordinal/parity_gap/arithmetic/RESULTS.md`, Section 4, equations (17)–(18). This component is **a cleaner all-prefix corollary of the same verified Yu estimate**, not the first effective run-divergence result. It removes the run-count prefactor in that bound, applies at every positive horizon without a no-crossing hypothesis, and states the odd-run count directly. An explicit deadline for any fixed number of odd runs follows.

The separate single-Subspace-Theorem argument remains a useful explanation in terms of short unit sums. Its qualitative conclusion is weaker than this effective consequence. None of these run-count statements bounds the density of odd bits or establishes descent.

All logarithms below are natural. Set

\[
L=L_r=2\cdot3^r+1,\quad
H_r=(3^{L+2}+c_r)/64,\quad
C=2\cdot10^{16},
\]

where `r≥1` and `c_r=29` for odd `r`, 13 for even `r`.

## 1. Exact moving cofactors

Let `w` be the first `t` actual bits, with `s` odd bits and affine offset `beta_t`. Then

\[
x_t=C^t(H_r)=\frac{3^{L+2+s}+B_t}{2^{t+6}},
\qquad B_t=c_r3^s+64\beta_t.
\tag{1}
\]

The append recurrence gives `0≤beta_t≤3^t−2^t` for every binary word: an even append keeps the offset, and an odd append changes it to `3 beta_t+2^t`. Consequently

\[
0<B_t\le B_t+2^{t+6}\le(c_r+64)3^t\le93\,3^t.
\tag{2}
\]

Both cofactors are odd. The cancellation of the two `64·2^t` terms gives the last bound even for the shifted cofactor.

For a positive even state, the maximal even run has length `v2(x_t)`. For a positive odd state, the maximal odd run has length `v2(x_t+1)`: while the steps remain odd,

\[
C^j(x_t)+1=3^j(x_t+1)/2^j.
\]

Thus, if `k≥1` equal bits start at time `t`, set `E=L+2+s` and choose `B=B_t` for zero bits or `B=B_t+2^(t+6)` for one bits. Then

\[
t+k+6\le v_2(3^E+B),
\tag{3}
\]

with equality for the whole maximal run from that state.

## 2. Original Yu theorem: hypotheses checked

Primary source: Kunrui Yu, *Linear forms in p-adic logarithms III*, Compositio Mathematica **91** (1994), 241–276, introductory statement on printed pages 241–242:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

The original PDF was reopened and those two pages were visually inspected for this task. Local audit cache: `yu-source/yu1994.pdf`, `yu-source/page_241.png`, `yu-source/page_242.png`. Web reference `turn239119147view0`; screenshots `turn139933186view0` and `turn139933186view1`.

The introductory statement permits any prime, including 2, and does not impose multiplicative independence or extra congruences on the bases. Its complex logarithms use principal arguments. The only nonvanishing requirement is the powered product minus one. These points matter here; restricted intermediate theorems inside the paper are not being substituted for its introductory conclusion.

Use the rational bases and exponents

\[
(\alpha_1,\alpha_2)=(3,-1/B),\qquad (b_1,b_2)=(E,1).
\]

The field is `Q`, so the degree, ramification index, and residue degree are `d=e=f=1`. Both bases are dyadic units. The product is negative, so its difference from one cannot vanish, even if the bases happen to be multiplicatively dependent. Its valuation is exactly `v2(3^E+B)`.

Take ordered height bounds `h1=2`, `h2=2(t+1)+8`. Equation (2) gives `ln B<2t+5`, and the principal logarithm of `−1/B` has modulus at most `ln B+pi`; thus all logarithmic-height, principal-logarithm, and `ln 2` conditions hold. Since the last exponent equals one, its 2-adic valuation is minimal. Yu's stated refinement permits `h'=max(h1,1)=2`.

His exact coefficient specializes to

\[
\Phi=22000\left(\frac{28.5}{\sqrt{\ln2}}\right)^6
       2h_2\ln40<K_0h_2,
\quad K_0=22000\cdot41^6\cdot8
=836018346416000.
\]

The integer majorant follows from `ln2>1/2`, `28.5 sqrt(2)<41`, and `ln40<4`. Yu's exponent maximum is `E≥9`. Since

\[
E\le3^{r+1}(t+1),\qquad
\ln E<2(r+1+\ln(t+1)),\qquad h_2\le10(t+1),
\]

the theorem and `20K0=16720366928320000<C` give

\[
\boxed{t+k+6<C(t+1)(r+1+\ln(t+1)).}
\tag{4}
\]

This is also the existing late-repetition theorem specialized to the words `0` and `1`. Their affine fixed points are 0 and −1, so positivity excludes both without a no-crossing premise.

## 3. A direct all-prefix count

For integer `T≥1`, let `J_r(T)` count constant runs and `R_r(T)` count odd runs in the first `T` actual bits, counting a final clipped run. Put

\[
M_r(T)=C(r+1+\ln(T+1)).
\]

If `0=t0<t1<...<tJ=T` are the run boundaries, (4) implies

\[
t_{j+1}+1<M_r(T)(t_j+1).
\]

Iterate from `t0+1=1`, and use binary alternation `J≤2R+1`. This proves the unconditional bounds

\[
\boxed{T+1<M_r(T)^{J_r(T)}\le M_r(T)^{2R_r(T)+1},}
\tag{5}
\]

\[
\boxed{R_r(T)>\frac12\left(
\frac{\ln(T+1)}{\ln M_r(T)}-1\right).}
\tag{6}
\]

No coefficient-crossing, avoidance, or convergence hypothesis is used. For every fixed `alpha>0`, this yields

\[
\liminf_{r\to\infty}
 \frac{R_r(\lfloor\alpha L_r\rfloor)\ln r}{r}
 \ge\frac{\ln3}{2}.
\tag{7}
\]

Indeed, the numerator logarithm in (6) is `r ln3+O_alpha(1)`, and its denominator is `ln r+O_alpha(1)`.

## 4. An explicit polynomial deadline for a fixed number of odd runs

Fix an integer `R≥0` and set `D_r=6·10^16(r+1)`. If

\[
\boxed{r\ge50(R+1)^2,}
\]

then the first prefix containing `R+1` odd runs has length at most

\[
\boxed{D_r^{2R+1}<3^r<L_r.}
\tag{8}
\]

For `1≤T≤L_r`, one has `ln(T+1)<2(r+1)`, so `M_r(T)<D_r`. Put `m=R+1` and `r0=50m²`. The elementary bounds

\[
6\cdot10^{16}<3^{36},\quad51<3^4,\quad m\le3^{m-1}
\]

give `D_r0<3^40 m²≤3^(2m+38)`. Moreover

\[
50m^2-(2m-1)(2m+38)
=46(m-1)^2+18(m-1)+10>0.
\]

Thus `D_r0^(2R+1)<3^r0`. This propagates to every larger `r`, because `2R+1≤r+1` and `(1+1/(r+1))^(2R+1)<3`. For `T=D_r^(2R+1)`, a count `R_r(T)≤R` would contradict (5): it would give `T+1<M_r(T)^(2R+1)<T`.

The constants are large, so the bounds are primarily structural. A large number of odd runs places no upper bound on their total length: for example, `(1^m0)^m` has arbitrarily many odd runs and odd density tending to one. These are formal examples, not asserted residual prefixes. Nothing here proves the `4L` balance target, low factor complexity, or descent.

## 5. Verification

`verify_effective_runs.py` records exact controls in `effective_runs_receipt.json`. It checks the offset/cofactor bounds exhaustively for small words; both maximal-run formulas for small positive integers; the moving identities on short actual prefixes; the integer coefficient majorant and deadline polynomial identity. It does not empirically test or reprove Yu's theorem, and it does not replay long trajectories. The source theorem and the written induction are the reasons the statements hold for all indices and horizons.
