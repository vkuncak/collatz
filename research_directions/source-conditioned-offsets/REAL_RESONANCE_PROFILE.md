# A real profile for deep arithmetic resonances

## Scope

The results below concern the uniform ensemble of positive compositions with
fixed total. They establish a real limiting law, quantitative convergence of
its characteristic function, and an exact specialization to the residual
source formula. They do **not** claim that the one composition selected by
integer admissibility is random or typical. The source-filter probability
remains exponentially small in the relevant compact mean range.

The probabilistic estimates use elementary composition counting, a sampling
coupling, and the fractional-moment argument also developed in
`partial-conditioning/PARTIAL_SOURCE_CONDITIONING.md`. No tilted renewal or
Fourier-decay theorem is needed for the results in this note.

Write `e(x)=exp(2 pi i x)` and `kappa=log_2 3`. Throughout, let
`K=[mu_-,mu_+]` be a fixed compact interval in `(kappa,infinity)`.

## 1. The real offset and its limiting perpetuity

For a positive composition `a_1+...+a_m=s`, write

\[
 S_j=\sum_{i=1}^j a_i,\quad S_0=0,\qquad
 B_m=\sum_{j=1}^m3^{m-j}2^{S_{j-1}},\qquad F_m=2^{-s}B_m>0.
\]

Under uniform composition sampling, reversal of `a` preserves the law. Thus
the real random variable `F_m` has the same distribution as

\[
 \widetilde F_m=\sum_{j=1}^m3^{j-1}2^{-S_j}. \tag{1}
\]

For `mu in K`, let `A_i` be independent positive geometric variables of mean
`mu`, so `P(A_i=a)=mu^{-1}(1-mu^{-1})^{a-1}`. Define

\[
 F_\mu=\sum_{j=1}^\infty3^{j-1}2^{-(A_1+\cdots+A_j)},
 \qquad \phi_\mu(\tau)=\mathbb E e(\tau F_\mu). \tag{2}
\]

### Lemma 1: uniform fractional moments and tails

There are constants `theta in (0,1)`, `rho in (0,1)`, and `C_K<infinity`
such that the series (2) converges almost surely and

\[
 \mathbb E F_\mu^\theta\le C_K,\qquad
 \mathbb E\left(\sum_{j>J}3^{j-1}2^{-(A_1+\cdots+A_j)}\right)^\theta
 \le C_K\rho^J. \tag{3}
\]

Uniformly over integers `m,s` with `s/m in K`, the fixed-sum law satisfies

\[
 \mathbb E\left(\sum_{j=J+1}^{m}3^{j-1}2^{-S_j}\right)^\theta
 \le C_K\rho^J\quad(0\le J\le m). \tag{4}
\]

In particular `E F_m^theta <= C_K`, with **no factor sqrt(m)**.

**Proof.** Set

\[
 r_\mu(\theta)=3^\theta\mathbb E2^{-\theta A_1}
 =\frac{3^\theta2^{-\theta}}
 {\mu-(\mu-1)2^{-\theta}}.
\]

The derivative of `log r_mu(theta)` at zero is `log3-mu log2<0`.
Compactness of `K` therefore gives a sufficiently small fixed `theta in(0,1)`
and a number `r_0<1` with `r_mu(theta)<=r_0` for every `mu in K`.
For a nonnegative sum, its `theta`-th power is at most the sum of the
`theta`-th powers of the terms. Thus the unconditioned bounds follow from
the geometric series `3^(-theta) sum r_0^j`; finiteness of this expectation
also proves almost-sure convergence of (2).

For the conditional law, set `mu=s/m` and condition independent
`Geom(mu)` variables on total `s`. This gives exactly the uniform positive
composition law. If `T_l=A_1+...+A_l`, the elementary negative-binomial
bounds are

\[
 \Pr_\mu(T_m=s)\ge c_Km^{-1/2},\qquad
 \sup_u\Pr_\mu(T_l=u)\le C_Kl^{-1/2}. \tag{5}
\]

For clarity, these follow directly from
`P(T_l=u)=binom(u-1,l-1)mu^{-l}(1-mu^{-1})^(u-l)` and Stirling's
bounds: the ratio of successive masses is
`(1-mu^{-1})u/(u-l+1)`, so a mode is at `u=mu l+O_K(1)`; at the
mean and at the mode the mass is bounded above and below by constant
multiples of `l^(-1/2)`, uniformly on `K`. The cases of bounded `l` are
absorbed into the constants.

For a nonnegative function `f` of the first `j<m` variables, independence
of the remaining variables gives

\[
 \mathbb E_\mu(f\mid T_m=s)
 \le C_K\sqrt{\frac{m}{m-j}}\,\mathbb E_\mu f. \tag{6}
\]

For `j=m`, use instead `C_K sqrt(m) E f`. Apply (6) with
`f=3^(theta(j-1))2^(-theta T_j)`. Terms with `j<=m/2` have a bounded
conditioning factor; terms with `j>m/2` have factor at most `C_K sqrt(m)`.
Consequently the sum of the conditional `theta`-moments after `J` is bounded
by

\[
 C_K\sum_{j>J,\ j\le m/2}r_0^j
 +C_K\sqrt m\sum_{j>\max(J,m/2)}r_0^j. \tag{7}
\]

This is at most `C_K rho^J`, for example with `rho=sqrt(r_0)` after
changing the constant. If `J<=m/2`, absorb `sqrt(m)r_0^(m/2)` into
`C_K r_0^(m/4)<=C_K rho^J`; if `J>m/2`, use `m<2J` and absorb
`sqrt(2J)r_0^J` into `C_K rho^J`. Subadditivity gives (4).

### Lemma 2: a quantitative fixed-prefix comparison

For `s/m in K` and `1<=J<=c_K m`, the first `J` parts of a uniform
positive composition differ in total variation from `Geom(s/m)^J` by at
most

\[
 C_K\frac{J^2}{m}+e^{-J}. \tag{8}
\]

**Proof.** A composition is a uniformly chosen set of `m-1` separators
among `M=s-1` positions. The gaps between successive separators are its
parts. The first `T` separator indicators can be coupled to sampling
labels with replacement from these `M` positions, with failure probability
at most `T(T-1)/(2M)`, by the usual collision union bound. The latter
indicators are independent Bernoulli variables of parameter
`p'=(m-1)/(s-1)`.

Set `p=m/s=1/mu`. Since

\[
 |p'-p|=\frac{s-m}{s(s-1)}=O_K(1/m),
\]

the first `T` indicators can further be coupled to iid Bernoulli(`p`)
with failure probability at most `T|p'-p|`. Choose
`T=ceil(4 mu_+ J)`, with `c_K` small enough that `T<=M`.
For the iid sample, exponential Markov applied to `2^(-number of
successes)` gives

\[
 \Pr(\operatorname{Bin}(T,p)<J)
 \le2^J(1-p/2)^T\le2^Je^{-pT/2}\le e^{-J}.
\]

Here `pT>=4J` and `log2<1`. When neither coupling fails and the
Bernoulli sample contains at least `J` successes, the first `J` gaps
agree. This proves (8).

The exact fixed-prefix formula is also useful. For fixed positive
`b_1,...,b_J` with total `B`,

\[
 \Pr(a_1=b_1,\ldots,a_J=b_J)
 =\frac{\binom{s-B-1}{m-J-1}}{\binom{s-1}{m-1}}.
 \tag{9}
\]

When `s/m->mu`, the factorial ratio tends to
`mu^(-J)(1-mu^(-1))^(B-J)`, the product geometric probability.

### Theorem 3: a uniform real characteristic-function profile

For every fixed `T<infinity`, uniformly over `s/m in K` and `|tau|<=T`,

\[
 \left|\mathbb E_{m,s} e(\tau F_m)-\phi_{s/m}(\tau)\right|
 \le C_{K,T}\frac{\log^2(m+1)}m.
 \tag{10}
\]

In particular, if `s_m/m->mu>kappa`, then `F_m` converges in
distribution to `F_mu`.

**Proof.** Work with the reversed representation (1). Truncate both
the conditional and iid sums after `J` terms. The inequality
`|e(x)-e(y)|<=C_theta |x-y|^theta` and Lemma 1 bound each tail error
by `C_(K,T) rho^J`. The two truncated sums differ in distribution by
at most the total variation in (8), so their characteristic functions
differ by at most twice that bound. Choose
`J=ceil(C_K log(m+1))`, with `C_K` large enough that both `rho^J`
and `e^(-J)` are at most `1/m`. This is permitted for all sufficiently
large `m`; increasing the final constant handles the finitely many
smaller `m`. This gives (10).

The law of `F_mu` depends weakly continuously on `mu in K`. Indeed,
every fixed finite vector of geometric variables does so, and the tail
bound (3) is uniform. Thus (10), or the same truncation argument, proves
the final convergence assertion. The characteristic functions are also
uniformly Holder continuous in `tau` with exponent `theta`, by (3).

## 2. The limiting real law is non-atomic

The independent tail of (2) gives the distributional recursion

\[
 F_\mu\ \overset d=\ 2^{-A}(1+3F_\mu'), \tag{11}
\]

where `A~Geom(mu)` and `F_mu'` is an independent copy of `F_mu`.
The random variable is strictly positive and finite almost surely.

If this law had an atom, let `M>0` be its maximal atom mass. A maximum
exists: there are only finitely many atoms of mass at least half the
positive supremum. Let `x>0` be an atom of mass `M`. Recursion (11)
then gives

\[
 M=\sum_{a\ge1}\Pr(A=a)
       \Pr\left(F_\mu'=\frac{2^a x-1}{3}\right)\le M.
\]

Every weight is positive. Equality forces each preimage
`(2^a x-1)/3` to have mass `M`. These are infinitely many distinct
points, an impossibility. Hence `F_mu` has no atoms.

No density, absolute continuity, or pointwise decay of `phi_mu(tau)` as
`|tau|->infinity` is claimed.

## 2a. Exact positive-moment threshold

The reason for using fractional moments can be stated exactly. For `t>0`, put

\[
 R_\mu(t)=\mathbb E(3\,2^{-A})^t
 =\frac{3^t}{1+\mu(2^t-1)}.
\]

Then

\[
 \boxed{\quad \mathbb E F_\mu^t<\infty
 \quad\Longleftrightarrow\quad R_\mu(t)<1.\quad} \tag{18}
\]

For sufficiency when `0<t<=1`, apply subadditivity to (2): the sum of
`t`-th moments is `3^(-t) sum_(j>=1) R_mu(t)^j`. For `t>=1`, Minkowski's
inequality bounds the `L^t` norm by
`(1/3)sum_(j>=1) R_mu(t)^(j/t)`. Both series converge when `R_mu(t)<1`.

For necessity, suppose the positive `t`-th moment is finite. Recursion (11)
and strict positivity give

\[
 \mathbb E F_\mu^t
 >\mathbb E(3\,2^{-A}F_\mu')^t
 =R_\mu(t)\,\mathbb E F_\mu^t.
\]

The positive finite moment can be cancelled, proving `R_mu(t)<1`.

In particular, `E2^(-A)=1/(mu+1)`. Tonelli's theorem applied to (2) gives

\[
 \mathbb E F_\mu=
 \begin{cases}
  1/(\mu-2),&\mu>2,\\
  +\infty,&\log_2 3<\mu\le2.
 \end{cases} \tag{19}
\]

Thus the original geometric mean two is a genuine first-moment boundary:
`F_2` is finite almost surely but has infinite mean. Every mean above
`log_2 3` still has some finite positive fractional moment.
These assertions do not invoke or establish a precise tail asymptotic.

Random affine recursions and perpetuities are established background; see
W. Vervaat (1979), *On a stochastic difference equation and a representation
of non-negative infinitely divisible random variables*, Advances in Applied
Probability 11, 750--783, DOI:10.2307/1426858; and P. Diaconis and
D. Freedman (1999), *Iterated Random Functions*, SIAM Review 41, 45--76,
DOI:10.1137/S0036144598338446. The formulas and proofs above are given
self-containedly for the present recursion; no literature-priority claim
or unverified general perpetuity theorem is used.

## 3. Deep primitive frequencies follow the real profile

For a modulus `3^k`, interpret the dyadic rational `F_m` modulo `3^k`.
If

\[
 \xi\equiv2^s\ell\pmod{3^k},\qquad 3\nmid\ell,
\]

then `xi` is primitive and its character is exactly

\[
 e\left(\frac{\xi F_m}{3^k}\right)
 =e\left(\frac{\ell B_m}{3^k}\right)
 =e(\tau_{m,s,k,\ell}F_m),\qquad
 \tau_{m,s,k,\ell}=\ell\frac{2^s}{3^k}. \tag{12}
\]

The first expression means modular evaluation; the last two are ordinary
real exponentials. The equality follows by cancelling the modular inverse
of `2^s`, not by identifying real and 3-adic limits.

If `h_m=2^{s_m}/3^{k_m}->0`, every prescribed real `tau` can be
approximated by `ell_m h_m` with `3` not dividing `ell_m` and
`|ell_m h_m-tau|<=2h_m`. Theorem 3 then gives

\[
 \mathbb E e\left(\frac{\xi_m F_m}{3^{k_m}}\right)
 =\phi_{s_m/m}(\tau)
 +O_{K,T}\left(\frac{\log^2(m+1)}m+h_m^\theta\right)
 \tag{13}
\]

uniformly for `|tau|<=T`. If `s_m/m->mu`, the coefficients converge
to `phi_mu(tau)`. The nondecay near `tau=0` is part of a full
structured resonance profile.

## 4. The residual leading term cancels at an explicit resonance

Let

\[
 L=L_r=2\cdot3^r+1,\qquad H_r=\frac{3^{L+2}+c_r}{64},\qquad
 b=v_2(H_r),\qquad y_0=H_r/2^b.
\]

Put

\[
 m=\lfloor17L/8\rfloor,\qquad k=L+m+2,
\]

and choose any integer `s<=4L` with `s/m in K`. For a uniform composition
of total `s`, define its positive real affine endpoint

\[
 Y_{r,m,s}=\frac{3^m y_0+B_m}{2^s}.
\]

It is a dyadic rational, so reduction modulo `3^k` is defined, but it need
not be an integer-admissible endpoint. Define

\[
 h_r=\frac{2^{s+b+6}}{3^k},\qquad
 \Gamma_r=\frac{3^m}{2^s}.
\]

The previously established constant-run bound at the initial checkpoint
implies `b=O(r)`. Since `m>=17L/8-1`,

\[
 h_r\le\frac{2^{b+6}}3
       \left(\frac{2^{32}}{3^{25}}\right)^{L/8}\longrightarrow0.
 \tag{14}
\]

This uses only the exact inequality `2^32<3^25` and `r=o(L)`.
Also `Gamma_r` decays exponentially in `m`, uniformly for `s/m in K`.

Choose `ell_r` with `3` not dividing `ell_r` and
`|ell_r h_r-tau|<=2h_r`, and put

\[
 \xi_r=2^{s+b+6}\ell_r\pmod{3^k},\qquad \tau_r=\ell_r h_r.
\]

The source formula gives the exact character identity

\[
 \begin{aligned}
 e\left(\frac{\xi_rY_{r,m,s}}{3^k}\right)
 &=e\left(\frac{\ell_r(3^{L+2+m}+c_r3^m+2^{b+6}B_m)}{3^k}\right)\\
 &=e\left(\frac{c_r\ell_r}{3^{L+2}}\right)e(\tau_r F_m)\\
 &=e\left(\frac{c_r\tau_r\Gamma_r}{2^{b+6}}\right)e(\tau_r F_m).
 \end{aligned} \tag{15}
\]

The leading source power contributes the integer `ell_r` and cancels
exactly. The remaining source phase tends to one because `Gamma_r->0`.
Combining (10), Holder continuity, and (15) yields the source-specific
ensemble statement

\[
 \boxed{\quad
 \mathbb E e\left(\frac{\xi_rY_{r,m,s}}{3^k}\right)
 =\phi_{s/m}(\tau)
 +O_{K,T}\left(
      \frac{\log^2(m+1)}m+h_r^\theta+\Gamma_r\right).
 \quad} \tag{16}
\]

The estimate is uniform over the stated totals and `|tau|<=T`.
For `tau=0`, this gives primitive coefficients tending to one. For general
`tau`, it identifies the real fluctuation profile at a frequency adapted
to the exact source formula. The dyadic source-admissibility filter still
selects at most one composition, and no statement about that selected
composition follows merely from (16).

## 5. Mean-free support obstruction at the same source scale

For completeness, consider **any** probability law supported on positive
`m`-part compositions whose total is at most `4L`. The number of such
compositions is `binom(4L,m)<=2^(4L)`. This remains a support bound after
mapping to forward offsets or affine endpoints modulo `3^k`, even if the
total is allowed to vary.

At `k=L+m+2` and `j=floor(L/2)`, smoothing uniformly within cosets of
`3^j Z/3^k Z` has total-variation distance at least

\[
 1-\frac{2^{4L}}{3^{k-j}}
 \ge1-\frac13\left(\frac{2^{32}}{3^{21}}\right)^{L/8}
 \longrightarrow1, \tag{17}
\]

because `k-j>=21L/8+1` and `2^32<3^21`.
This simple obstruction covers all means but gives less information than
the real resonance profile in its supercritical range.

## Consequence for the research objective

At the depth where the long ternary source congruence is retained, the
appropriate averaged object has structured resonances governed by a real
random affine recursion. Deep uniformization is false. The next arithmetic
task remains to exploit the exact dyadic source filter together with this
ordered real offset structure to control a particular bad cumulative-total
or no-descent event. Neither an unconditioned profile nor non-atomicity
provides the missing pointwise transfer.
