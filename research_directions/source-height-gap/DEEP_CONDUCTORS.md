# Beyond the word-length conductor: positive results and resonances

Status: frozen after independent mathematical reviews by both the source-arithmetic and proof-strategy agents, including the noncompact-mean qualification. The diagnostic recurrence was also checked, with its zero boundary convention stated explicitly. The companion FREEZE_SHA256.txt records the final source hashes.

## Scope and notation

Let `C_(m,u)` be the uniform positive-composition law, with `mu=u/m` in a fixed compact interval above `kappa=log_2 3`. Write

\[
 B_m=\sum_{j=1}^m3^{m-j}2^{S_{j-1}},\qquad F_m=2^{-u}B_m,
 \qquad
 \chi_{k,\xi}(z)=\exp\!\left(2\pi i\xi[z]_{3^k}/3^k\right).
\]

The existing theorem gives arbitrary polynomial decay at every primitive conductor `3^k` with `k<=m`. The previously established real fractional moment gives a coefficient near one when `2^u/3^k` tends to zero. This note studies the intervening conductors.

There are three proved conclusions.

1. **Positive extension:** arbitrary polynomial primitive decay holds uniformly through `k=m+O(log m)`.
2. **Inside boundary obstruction:** when the mean is at least two, at every sufficiently large length some conductor within a fixed distance below `floor(u/kappa)` has a primitive coefficient of magnitude bounded away from zero. For every fixed rational supercritical mean, a positive-density subsequence has such nondecay at the exact conductor `floor(u/kappa)`.
3. **A logarithmic band:** for means in a compact interval strictly above two, a positive-kernel argument gives polynomially large primitive coefficients somewhere within an `O(log m)` band below the division-budget boundary, at every sufficiently large length.

The remaining regime with a fixed positive linear division-budget slack is not settled here. All results concern composition ensembles and their exact partial-cylinder translates, not the completion selected by an individual integer source.

## 1. Logarithmically many additional conductor digits

**Theorem 1.** Fix `K compactly contained in (kappa,infinity)` and `D>=0`. For every `A>0`,

\[
 \left|\mathbb E_{\mathcal C_{m,u}}\chi_{k,\xi}(F_m)\right|
 \le C_{A,K,D}k^{-A}
 \quad
 \left(1\le k\le m+D\log(m+1),\quad3\nmid\xi,\quad u/m\in K\right).
\tag{1}
\]

**Proof.** The old all-conductor theorem covers `k<=m`. For `d=k-m>=1`, prepend `d` valuations equal to one, producing a length-`k` word of total `u+d`. The source

\[
 z=2^{d+1}-1
\]

has its first `d` actual Syracuse valuations equal to one: after `i<=d` such steps its odd state is `3^i 2^(d+1-i)-1`. At source precision `h=d+1`, the exact partial-source factorization therefore has `p=d,c=1`, and its adjusted suffix is exactly uniform on `C_(m,u)`.

The padded offset is a deterministic translate of `F_m`; explicitly,

\[
 F_k(\underbrace{1,\ldots,1}_{d},b)
 =F_m(b)+3^m2^{-(u+d)}(3^d-2^d).
\tag{2}
\]

The padded mean `(u+d)/(m+d)` stays in a fixed compact interval above `kappa` for all sufficiently large `m`, uniformly when `d<=D log(m+1)`. Also `h-1=d<=D log(k+1)`. Apply the established logarithmic-source all-conductor theorem at the full padded conductor `3^k`, then remove the translation phase. The finitely many remaining `m` are covered by increasing the constant. This proves (1).

If an arbitrary partial dyadic source cylinder has adjusted parameters `(m,u)`, its full offset is exactly `F_m+Delta`. Hence (1) also applies to that conditional full-offset law, with no probability loss from the original cylinder.

## 2. Constant resonances just inside the division budget

The previously established real profile is

\[
 \mathbb E_{\mathcal C_{m,u}}e^{2\pi i tF_m}
 =\phi_{u/m}(t)+O_{K,T}\!\left(\frac{\log^2(m+1)}m\right),
 \qquad |t|\le T,
\tag{3}
\]

where `phi_mu(t)=E exp(2 pi i t F_mu)` and `F_mu` is the positive real perpetuity. For any integer `ell`,

\[
 \chi_{k,2^u\ell}(F_m)
 =\exp\!\left(2\pi i\ell\frac{2^u}{3^k}F_m\right).
\tag{4}
\]

This identity cancels the modular dyadic denominator exactly.

### 2.1 Every length, for means at least two

The companion note `NON_HAAR_PERIODIZATION.md` proves that for `mu>=2` and every `t>0`, the circle law of `t F_mu mod1` is not Haar. The proof is short. The binary affine recursion gives

\[
 \phi_\mu(2x)=q\phi_\mu(x)+p e^{2\pi ix}\phi_\mu(3x),
 \qquad p=1/\mu,\quad q=1-p.
\]

If all nonzero integer harmonics at spacing `t` vanished, then
`|phi_mu(lt/2)|=(p/q)^J |phi_mu(3^J lt/2)|` for every integer `l!=0`. For `mu>2`, boundedness makes this zero as `J` grows. At `mu=2`, Haar periodization would first force the real law to be absolutely continuous: the projection of every real Lebesgue-null set onto the circle is null. Riemann--Lebesgue then makes the same limit zero. Thus all harmonics also vanish at spacing `t/2`; iteration contradicts continuity at zero.

Joint continuity in `mu,t` and compactness imply: for every compact interval `K subset [2,infinity)` there exist a finite integer `L` and `c>0` such that

\[
 \max_{1\le\ell\le L}|\phi_\mu(\ell t)|\ge2c
 \qquad(\mu\in K,\ 1\le t\le3).
\tag{5}
\]

**Theorem 2.** For every compact interval `K subset [2,infinity)`, there are `c>0,C<infinity` such that, for every sufficiently large `m` and every `u/m in K`, there exist an integer `j` and a primitive frequency `xi mod3^j` satisfying

\[
 \left\lfloor\frac u\kappa\right\rfloor-C
 \le j\le\left\lfloor\frac u\kappa\right\rfloor,
 \qquad j>m,
 \qquad
 \left|\mathbb E\chi_{j,\xi}(F_m)\right|\ge c.
\tag{6}
\]

**Proof.** Put `k=floor(u/kappa)` and `t=2^u/3^k in[1,3)`. Choose `ell<=L` from (5). The profile (3), uniformly up to frequency `3L`, makes the magnitude in (4) at least `c` for all sufficiently large `m`. Write `ell=3^v ell_0`, where `3` does not divide `ell_0`. Reduce to conductor `j=k-v` and primitive frequency `xi=2^u ell_0 mod3^j`. The loss is at most `floor(log_3 L)`, a fixed constant. Since `u/m>=2>kappa`, one has `j>m` eventually. This proves (6).

This result includes the geometric mean two, and does not depend on choosing a subsequence of lengths. The constants supplied by compactness are nonnumeric.

### 2.2 Exact boundary conductor on a positive-density subsequence

**Theorem 3.** Fix any rational `mu=a/b>kappa`, with positive integers `a,b`. For `m=bN,u=aN` and `k_N=floor(u/kappa)`, there are `c>0` and a set of positive natural density in the index `N` on which

\[
 \left|\mathbb E_{\mathcal C_{bN,aN}}
       \chi_{k_N,2^{aN}}(F_{bN})\right|\ge c.
\tag{7}
\]

In particular, this gives exact-conductor nondecay for rational means between `kappa` and two as well.

**Proof.** A probability measure supported on `[0,infinity)` has a characteristic function that cannot vanish on an open real interval. To see this, its transform `f(z)=E exp(2 pi i z F_mu)` is holomorphic on the upper half-plane and continuous on the real axis. If it vanished on an interval, reflection across that interval (or the same construction checked by Morera's theorem) would give a holomorphic extension with an interval of zeros. The identity theorem would force `f` to be zero in the upper half-plane, contradicting `f(i)>0`.

Thus there is an interval `I subset (1,3)` on which `|phi_mu(t)|>=2c` for some `c>0`. Since `kappa` is irrational, the sequence of fractional parts `{aN/kappa}` is equidistributed modulo one. Therefore

\[
 t_N=\frac{2^{aN}}{3^{\lfloor aN/\kappa\rfloor}}
     =3^{\{aN/\kappa\}}
\]

belongs to `I` on a set of positive density. For completeness, equidistribution of this irrational rotation follows from the geometric-series formula for every nonzero integer Fourier mode, followed by trigonometric approximation of interval indicators. Apply (3)--(4) at those indices to obtain (7). The frequency is already primitive, so no conductor loss occurs.

## 3. A logarithmic band with polynomially large coefficients

The finite-composition lower-tail theorem in the companion note `SMALL_TAIL_AND_CARRY.md` is essential here. A limiting-law statement alone would not control the shrinking scales used in this argument.

For `K=[mu_-,mu_+] subset (2,infinity)`, put

\[
 \beta=-\log_2(1-1/\mu_-)\in(0,1),\qquad
 \sigma=\frac{\beta}{1-\beta}.
\]

For each fixed `E>0`, the exact finite tail estimate gives

\[
 \Pr_{\mathcal C_{m,u}}(F_m\le\varepsilon)
 \ge c_{K,E}\varepsilon^\beta,
 \qquad m^{-E}\le\varepsilon\le1,
\tag{8}
\]

uniformly for large `m` and `u/m in K`. Its underlying exact identity is obtained by subtracting `q` from the last chronological valuation:

\[
 \Pr_{m,u}(F_m\le2^{-q}x)
 =\frac{\binom{u-q-1}{m-1}}{\binom{u-1}{m-1}}
    \Pr_{m,u-q}(F_m\le x),\qquad0<x\le1.
\]

For `q=O(log m)`, the binomial ratio is comparable to
`(1-1/(u/m))^q`; a fixed positive probability below `1/2` follows from the uniform fractional moment and a fixed final-valuation shift. This gives (8) with the exact exponent shown.

**Theorem 4.** Fix `K subset (2,infinity)` and `D>0`. There are `c,C>0` such that, for all sufficiently large `m`, all `u/m in K`, and every integer `k` satisfying

\[
 1\le\tau:=\frac{2^u}{3^k}\le m^D,
\]

there are a conductor exponent `j` and a primitive frequency `xi mod3^j` with

\[
 k-\sigma\log_3\tau-C\le j\le k,\qquad j>m,
 \qquad
 \left|\mathbb E\chi_{j,\xi}(F_m)\right|
 \ge c\tau^{-\sigma}.
\tag{9}
\]

Hence an arbitrary-polynomial upper bound cannot hold uniformly throughout the resulting `O(log m)` band below the division-budget boundary. The assertion gives a frequency and possibly a slightly smaller conductor, rather than guaranteeing a primitive witness at every prescribed `k`.

**Proof.** For an integer `H>=1`, use the normalized Fejer kernel

\[
 K_H(x)=\frac1{H+1}
  \left(\frac{\sin(\pi(H+1)x)}{\sin(\pi x)}\right)^2
 =\sum_{|\ell|\le H}\left(1-\frac{|\ell|}{H+1}\right)e^{2\pi i\ell x}.
\]

For `0<=x<=1/(2(H+1))`, the elementary sine bounds give
`K_H(x)>=4(H+1)/pi^2`. Consequently (8) yields

\[
 \mathbb EK_H(\tau F_m)
 \ge a_{K,E}(H+1)^{1-\beta}\tau^{-\beta}
\tag{10}
\]

whenever `1/[2(H+1)tau]>=m^(-E)`.

Choose `E=D/(1-beta)+1` and then a sufficiently large fixed `L`, depending only on `K,D`. Put `H=ceil(L tau^sigma)`. Since `tau<=m^D`, the scale condition in (10) holds for all sufficiently large `m`; the extra `+1` in `E` absorbs fixed constants. Also `sigma(1-beta)=beta`, so `L` can be chosen to make (10) at least two.

The Fourier expansion of the kernel then gives

\[
 1+2\sum_{\ell=1}^H
 \left(1-\frac{\ell}{H+1}\right)
 \Re\mathbb E e^{2\pi i\ell\tau F_m}\ge2.
\]

Since twice the sum of the displayed weights is `H`, some `1<=ell<=H` satisfies
`|E exp(2 pi i ell tau F_m)|>=1/H`. Write `ell=3^v ell_0`, `3` not dividing `ell_0`. By (4), this is the primitive coefficient at conductor `j=k-v` and frequency `2^u ell_0`. Thus

\[
 v\le\log_3 H\le\sigma\log_3\tau+\log_3(L+1),\qquad
 H^{-1}\ge(L+1)^{-1}\tau^{-\sigma}.
\]

Finally,

\[
 j\ge \frac{\mu_-}{\kappa}m
       -D(1+\sigma)\log_3m-C>m
\]

for all sufficiently large `m`. This proves (9), including that the reduced frequency is nontrivial.

The conclusion is unchanged in magnitude after any exact partial source cylinder with these adjusted parameters: its full offset is a deterministic translate of `F_m`.

## 4. Why the upper mean bound matters

The fixed compact mean interval cannot simply be omitted from a statement whose positive slack is measured in units of word length. There is an explicit counterexample with growing means.

**Proposition 5.** Let `m>=4`, `u=m^3`, and

\[
 k=\left\lfloor\frac{u-m}{\kappa}\right\rfloor.
\]

Then `m<=u-kappa k<m+kappa`, but at the primitive frequency `xi=2^u mod3^k`,

\[
 \left|\mathbb E\chi_{k,2^u}(F_m)-1\right|
 \le\frac8m+12\pi\left(\frac38\right)^m\longrightarrow0.
\tag{10a}
\]

**Proof.** The exact tail of the last positive-composition part gives

\[
 \begin{aligned}
 \Pr(a_m<3m)
 &=1-\prod_{i=0}^{3m-2}\frac{u-m-i}{u-1-i}\\
 &\le\frac{(3m-1)(m-1)}{u-3m+1}\le\frac4m.
 \end{aligned}
\]

The product inequality uses `1-product(1-x_i)<=sum x_i`; all its factors are positive. The universal offset bound on the first `m-1` parts yields, on `a_m>=3m`,

\[
 F_m=2^{-a_m}(3F_{m-1}+1)
 \le2(3/2)^m2^{-3m}.
\]

Here `tau=2^u/3^k` lies in `[2^m,3*2^m)`, so `tau F_m<=6(3/8)^m` on that event. Bound the phase error by two on its complement and by `2*pi*tau*F_m` on the event, and use (4).

This example has `u/m=m^2` and a vanishing relative slack `(u-kappa k)/u`. It does **not** refute the desired compact-mean extension, nor an extension requiring a fixed positive fraction of the total division budget as slack.

## 5. What the existing damping proof does not yet establish

The desired remaining statement would give rapid decay uniformly when

\[
 m<k\le\frac{u-\epsilon m}{\kappa}
\]

for a fixed positive slack `epsilon`. None of the obstructions above disproves that statement. No earlier obstruction with such a fixed linear slack has been proved here.

The old renewal induction cannot simply replace the word-length modulus by `3^k`. If its current paired horizontal coordinate is `j`, the deterministic triangle lemma bounds the remaining triangle height by approximately `kappa(k-2j)`. The random word has only approximately `m/2-j` pairs remaining. The old proof needs a top crossing to occur before a uniform fraction of those remaining pairs, which used the bound `kappa(m-2j)` and the strict geometric drift. For `k>m`, the extra `k-m` does not decrease with that remaining horizon; the needed uniform estimate fails near the truncated right boundary.

The inequality `u>kappa k` pays for escaping one maximal initial triangle in the expected budget. It does not, by itself, control a later large triangle near that truncated boundary. An extension needs an additional arithmetic/geometric restriction or a different stopped argument. This identifies a gap in the proposed proof method, not a disproof of the desired Fourier estimate.

## 6. Diagnostic computations and an exact recurrence

For reproducible diagnosis, define the normalized exponential sum

\[
 Z_l(v)=\mathbb E_{\mathcal C_{l,v}}
      \exp\!\left(2\pi i\eta B_l/3^{d+l}\right),\qquad d=k-m.
\]

For `l>=2` and `v>=l`, appending the final valuation gives the exact recurrence

\[
 Z_l(v)=\frac{v-l}{v-1}Z_l(v-1)
       +\frac{l-1}{v-1}
          e^{2\pi i\eta2^{v-1}/3^{d+l}}Z_{l-1}(v-1),
\tag{11}
\]

with `Z_1(v)=exp(2 pi i eta/3^(d+1))` for `v>=1`, and the convention `Z_l(v)=0` for `v<l`. In particular, the first term at `v=l` has zero weight. Its output `Z_m(u)` equals the coefficient at primitive frequency `xi=2^u eta mod3^k`. This permits `O(mu*m^2)` arithmetic operations per frequency instead of enumerating all compositions.

The script `probe_deep_characters.py` checked (11) against direct enumeration in 480 finite cases; binary64 discrepancies were below `1.2e-15`. Its saved output and `deep_character_negative_scans.json` are diagnostic floating-point computations, not certified inequalities. They sample powers of two in both directions and some random primitive frequencies. They do not search all frequencies and do not prove an asymptotic rate or rule out an arithmetic obstruction.

The probes showed small sampled coefficients at fixed positive linear slack, and persistent bounded-scale real profiles at the division boundary, consistent with the proved statements. The mathematical conclusions in Sections 1--3 do not rely on these computations.
