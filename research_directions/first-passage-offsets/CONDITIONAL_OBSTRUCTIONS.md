# Two obstructions to extending conditioned Syracuse mixing

These are elementary deductions, not statements imported from Tao. They concern
the random offset under a **fixed total valuation**, and distinguish this law
from the unconditioned geometric law in Tao's paper. They do not assert anything
about the actual residual trajectory.

## Definitions

Let `m >= 1`, `s >= m`, and choose a positive composition
`a_1+...+a_m=s` uniformly. Put

\[
 S_j=\sum_{i=1}^j a_i,\quad S_0=0,\qquad
 B_m=\sum_{j=1}^m3^{m-j}2^{S_{j-1}},\qquad
 F_m=2^{-s}B_m\pmod {3^m}.
\]

Denote the law of `F_m` on `G_m=Z/3^m Z` by `P_{m,s}`. For
`0 <= k <= m`, let `U_{k,m}` be uniform on the subgroup
`3^k Z/3^m Z`. Total variation means `sup_A |P(A)-Q(A)|`, with
values in `[0,1]`.

## 1. An entropy obstruction to full fine-scale smoothing

### Proposition 1

For every `m,s,k` as above,

\[
 d_{\rm TV}(P_{m,s},P_{m,s}*U_{k,m})
 \ge 1-\frac{\binom{s-1}{m-1}}{3^{m-k}}.
 \tag{1}
\]

The right side can be negative, in which case the trivial lower bound zero is
stronger.

**Proof.** The support `A` of `P_{m,s}` has at most
`K=binom(s-1,m-1)` points, because that is the number of compositions. At each
point, the convolution assigns mass at most `3^{k-m}`: its mass is the total
`P_{m,s}`-mass of one coset, divided by the coset cardinality `3^{m-k}`.
Thus `(P_{m,s}*U_{k,m})(A) <= K 3^{k-m}`, whereas `P_{m,s}(A)=1`.
Testing total variation on `A` proves (1). No injectivity of the offset map
is required.

### Corollary 2: a rational mean strictly above the drift threshold

Take

\[
 m=5q,\quad s=8q,\quad k=\lfloor q/10\rfloor,\qquad
 \rho=\frac{8^8}{5^5 3^8}<\frac56.
\]

Then

\[
 d_{\rm TV}(P_{5q,8q},P_{5q,8q}*U_{k,5q})
 \ge 1-3^k\rho^q\longrightarrow1.
 \tag{2}
\]

In particular, an analogue of Tao's full fine-scale estimate, with an error
`O_A(k^{-A})` for all `k <= m`, is false for this conditioned law.

**Proof.** The elementary binomial bound

\[
 \binom{8q}{5q}\left(\frac58\right)^{5q}
 \left(\frac38\right)^{3q}\le1
\]

gives

\[
 \binom{8q-1}{5q-1}\le\binom{8q}{5q}
 \le\left(\frac{8^8}{5^5 3^3}\right)^q.
\]

Substitute in (1). The exact comparisons

\[
 6\cdot8^8=100663296<102515625=5^6 3^8,
 \qquad 3\cdot5^{10}<6^{10}
\]

show that `3^k rho^q <= (3^(1/10) 5/6)^q` tends to zero.
Finally, `8/5 > log_2 3` follows from `2^8=256>243=3^5`.

Thus this obstruction overlaps the mean range in which a tilted extension
of primitive Fourier decay can plausibly hold. Primitive Fourier decay and
full fine-scale total-variation smoothing must not be identified for the
fixed-sum laws. The projective consistency and entropy argument used to pass
between them in the unconditioned law do not automatically survive conditioning.

More generally, if `s/m -> mu>1`, the logarithm of the support upper bound is

\[
 m h(\mu)+O(\log m),\qquad
 h(\mu)=\mu\log\mu-(\mu-1)\log(\mu-1),
\]

when `s=mu m+O(1)`. Therefore (1) tends to one for `k=o(m)` whenever
`h(mu)<log3`. The threshold is approximately `1.6417941207724804`.
This numerical threshold is only explanatory; Corollary 2 uses exact integers.

## 2. Primitive Fourier decay fails uniformly in a low-mean band

### Proposition 3

For every integer `m>=1` and `m<=s<=floor(21m/20)`, put

\[
 \xi_{m,s}=2^s\pmod {3^m}.
\]

Then `3` does not divide `xi_{m,s}`, and

\[
 \boxed{\quad
 \left|\mathbb E_{P_{m,s}}
 \exp\left(\frac{2\pi i\xi_{m,s} F_m}{3^m}\right)\right|
 \ge 1-\frac{4\pi}{17}>0.
 \quad} \tag{3}
\]

This holds for **every finite m**, not just along a subsequence or in a limit.
In particular, no primitive Fourier-decay conclusion tending to zero can hold
at the fixed interior mean `s/m -> 21/20`.

The sign convention for the Fourier transform is immaterial: changing it
conjugates the coefficient and preserves its magnitude.

### Proof, step 1: recover the real inverse-offset sum

By the choice of frequency,

\[
 \exp\left(\frac{2\pi i\xi_{m,s}F_m}{3^m}\right)
 =\exp(2\pi i Z_m),\qquad
 Z_m=\frac{B_m}{3^m}
 =\sum_{j=1}^m\frac{2^{S_{j-1}}}{3^j}.
 \tag{4}
\]

This identity is exact, not an approximation or an interchange of real and
3-adic limits. The factor `2^s` cancels the modular inverse in `F_m` before
the additive character is evaluated.

### Proof, step 2: factorial moments of a uniform weak composition

Write `t=s-m` and `e_i=a_i-1`. The vector `e` is uniform among the weak
compositions of `t` into `m` parts. For `0<=k<=m`, put
`R_k=e_1+...+e_k`; then `S_k=k+R_k`.

For every integer `l>=0`,

\[
 \mathbb E(R_k)_{\underline l}
 =\frac{(t)_{\underline l}(k)^{\overline l}}
 {(m)^{\overline l}}.
 \tag{5}
\]

An underline denotes a falling factorial and an overline a rising factorial.
For `l>t`, the right side is zero. To prove (5), use the elementary generating
function

\[
 \sum_{e_1,\ldots,e_m\ge0}
 x^{e_1+\cdots+e_m} z^{e_1+\cdots+e_k}
 =(1-zx)^{-k}(1-x)^{-(m-k)}.
\]

Differentiating `l` times in `z` and evaluating at `z=1` gives
`(k)^(rising l) x^l (1-x)^(-m-l)`. Its coefficient of `x^t`, divided by
`binom(t+m-1,t)`, is precisely (5). This also includes `k=0` and `k=m`.

Since `2^{R_k}=sum_l binom(R_k,l)`, formula (5) implies, with `delta=t/m<1`,

\[
 \begin{aligned}
 \mathbb E2^{R_k}
 &=\sum_{l=0}^{t}\frac{(k)^{\overline l}}{l!}
       \frac{(t)_{\underline l}}{(m)^{\overline l}}\\
 &\le\sum_{l=0}^{\infty}\frac{(k)^{\overline l}}{l!}\delta^l
 =(1-\delta)^{-k}.
 \end{aligned}
 \tag{6}
\]

The coefficient inequality follows term by term from
`(t-i)/(m+i)<=t/m`; zero falling factorials cause no problem.
For `delta<=1/20`, this gives

\[
 \mathbb E2^{S_k}\le(40/19)^k.
 \tag{7}
\]

### Proof, step 3: rotate around the deterministic lower bound

Because all `a_i>=1`,

\[
 Z_m\ge z_m:=\frac13\sum_{k=0}^{m-1}(2/3)^k
 =1-(2/3)^m.
\]

By (7),

\[
 \begin{aligned}
 \mathbb E(Z_m-z_m)
 &\le\frac13\sum_{k=0}^{m-1}
       \left[(40/57)^k-(2/3)^k\right]\\
 &\le\frac13\sum_{k=0}^{\infty}
       \left[(40/57)^k-(2/3)^k\right]
 =\frac{19}{17}-1=\frac2{17}.
 \end{aligned}
 \tag{8}
\]

The summands are nonnegative, so extending the sum is valid. Rotating the
coefficient in (4) by `exp(-2 pi i z_m)` does not change its magnitude. Now

\[
 \begin{aligned}
 \left|\mathbb E e^{2\pi i Z_m}\right|
 &=\left|\mathbb E e^{2\pi i(Z_m-z_m)}\right|\\
 &\ge1-\mathbb E\left|e^{2\pi i(Z_m-z_m)}-1\right|\\
 &\ge1-2\pi\mathbb E(Z_m-z_m)
 \ge1-\frac{4\pi}{17}.
 \end{aligned}
\]

This proves (3). Positivity follows, for example, from `pi<4`, which gives
the weaker completely explicit lower bound `1/17`.

### A general parameter version

The same argument works for `0<=delta_0<1/3` and `s-m<=delta_0 m`. It gives

\[
 \left|\widehat P_{m,s}(2^s)\right|
 \ge 1-\frac{4\pi\delta_0}{1-3\delta_0}.
 \tag{9}
\]

Indeed the geometric ratio in (7) becomes `2/[3(1-delta_0)]`, and the
expectation excess over `z_m` is at most
`(1-delta_0)/(1-3delta_0)-1=2delta_0/(1-3delta_0)`.
The lower bound in (9) is positive whenever
`delta_0<1/(3+4pi)`.

## 3. What these results do and do not imply

The first obstruction is valid even at mean `8/5 > log_2 3`: a proof of
primitive Fourier decay in a compact interval above the drift threshold
does not automatically extend to full conditional mixing. The second gives
an interior mean `21/20` at which primitive decay itself fails.

Neither is an obstruction to the proposed `mu in [32/17,2]` primitive Fourier
estimate. Neither disproves actual residual descent. They show that a route
which tries to handle every bad actual valuation sum by a blanket conditional
mixing statement needs a separate treatment of the extreme lower tail.

The actual residual source is also sparse and has a deeper 3-adic congruence;
even a valid conditional mixing estimate for random compositions does not
establish membership or typicality of its one actual composition.

## 4. Other source-specific attempts checked

The exact adjacent-index relation is

\[
 64H_{r+1}-c_{r+1}
 =\frac{(64H_r-c_r)^3}{3^6}.
\]

It is obtained from `L_{r+1}+2=3(L_r+2)-6`. A bounded fixed word gives an affine
map of the input and cannot map this cubic value to `H_r` for infinitely many
indices. This is only a warning against a fixed-word induction, not an obstacle
to variable words or actual descent. It is not proposed as a new main-report
result.

The existing parameter isometry already says that on each parity branch of
`r`, every fixed finite parity word occurs in one dyadic parameter class.
Consequently, fixed-resolution equidistribution and initial-residue arguments
alone cannot supply a word-uniform bound at the diagonal horizon `4L_r`.

## Primary comparison source

Terence Tao, *Almost all orbits of the Collatz map attain almost bounded values*,
arXiv:1909.03562v7 (16 July 2026), specifically Propositions 1.14 and 1.17,
Remark 1.15, and Section 6. https://arxiv.org/html/1909.03562v7

The proofs above are self-contained. This source is cited to identify exactly
which proposed extensions the counterexamples exclude, not as the source of
the counterexamples.
