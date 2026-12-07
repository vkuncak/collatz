# Exact partial-source conditioning and the surviving Fourier depth

Status: written mathematical proof; independent assistant review passed. Integrated in the source-conditioned research component. The Fourier conclusions use the fixed-total and all-conductor theorems already established in `research_report/sections/first_passage_offsets.tex` and `conductor_corollary.tex`. The arithmetic factorization, censored normalization, and conductor obstruction are proved here. The companion exact checker passed on 4,095 compositions, 47,437 partial-word identities, 16,299 nonempty source fibers, and 10,563 source residues including empty fibers; these finite checks audit the algebra and do not substitute for the analytic proofs.

## 1. Definitions and the partial filter

For an odd positive source `z`, let its actual Syracuse data be

\[
 z_0=z,\qquad \alpha_i=v_2(3z_{i-1}+1),\qquad
 z_i=(3z_{i-1}+1)/2^{\alpha_i},\qquad
 T_j=\alpha_1+\cdots+\alpha_j,\quad T_0=0.
\]

For a formal positive composition `a=(a_1,...,a_n)` with total `s`, define

\[
 S_j=\sum_{i\le j}a_i,\quad S_0=0,\qquad
 B_j(a)=\sum_{i=1}^j3^{j-i}2^{S_{i-1}},\quad B_0=0,
 \qquad F_j(a)=2^{-S_j}B_j(a).
\]

Its exact-source residue is

\[
 r_{n,s}(a)=3^{-n}(2^s-B_n(a))\pmod{2^{s+1}}.
\tag{1}
\]

It is an odd residue. A full source filter is the condition `r_(n,s)(a)=z mod2^(s+1)`. Here we retain only `h` source bits:

\[
 E_h(z)=\{a\in\mathcal C_{n,s}:r_{n,s}(a)\equiv z\pmod{2^h}\},
 \qquad 1\le h\le s.
\tag{2}
\]

The upper bound `h<=s` is intentional; the endpoint `h=s+1` is treated separately below. Since `2^s=0 mod2^h` in this range, (2) is equivalently

\[
 3^n z+B_n(a)\equiv0\pmod{2^h}.
\tag{3}
\]

Define the last fully visible odd checkpoint and the censored next valuation by

\[
 p=p(z,h):=\max\{j\ge0:T_j<h\},\qquad
 c:=h-T_p\ge1.
\tag{4}
\]

Thus `alpha_1,...,alpha_p` are completely determined within the first `h` shortcut parity positions, while the next valuation is only known to be at least `c`. The strict inequality in `T_p<h` is essential. An odd checkpoint exactly at time `h` is outside the first `h` parity inputs.

Finally put

\[
 m=n-p,\qquad u=s-h+1.
\tag{5}
\]

## 2. Exact conditional composition theorem

**Theorem 1 (cylinder factorization).** The event `E_h(z)` is empty if `p>=n` or `u<m`. Otherwise it consists exactly of the words

\[
 a=(\alpha_1,\ldots,\alpha_p,\ b_1+c-1,b_2,\ldots,b_m),
 \qquad b\in\mathcal C_{m,u}.
\tag{6}
\]

Consequently, conditional on `E_h(z)`, the adjusted suffix `b` is a uniform positive composition of `u` into `m` parts. The exact probability is

\[
 \boxed{\quad
 \Pr_{\mathcal C_{n,s}}(E_h(z))
 =\frac{\binom{s-h}{m-1}}{\binom{s-1}{n-1}}.
 \quad}
\tag{7}
\]

The zero cases use the empty-event convention rather than conditioning on an event of probability zero.

### Proof

Suppose (3) holds. For any `j<n` with `S_j<h`, expand the final numerator at checkpoint `j`:

\[
 3^n z+B_n
 \equiv3^{n-j}(3^jz+B_j)
       +3^{n-j-1}2^{S_j}\pmod{2^{S_j+1}}.
\tag{8}
\]

All subsequent terms vanish because their exponents are at least `S_j+1`. Since the left side is zero modulo `2^h`, (8) implies

\[
 v_2(3^jz+B_j)=S_j.
\]

Induction through the recurrence `B_j=3B_(j-1)+2^(S_(j-1))` therefore identifies all these complete valuations with the actual `alpha_i`.

Let `j` be the last formal checkpoint with `S_j<h`; it exists because `S_0=0<h` and `S_n=s>=h`. All offset terms following `3^(n-j-1)2^(S_j)` have exponent at least `h`, so (3) gives

\[
 3z_j+1\equiv0\pmod{2^{h-S_j}}.
\]

Thus the actual next valuation is at least `h-S_j`, and the actual next odd checkpoint is not before time `h`. It follows that `j=p`, all preceding valuations are the prescribed `alpha_i`, and `a_(p+1)>=c`.

Conversely, if the complete prefix agrees and `a_(p+1)>=c`, the actual divisibility `2^c | (3z_p+1)` makes the displayed final-numerator expansion vanish modulo `2^h`. Hence (3) holds.

Subtracting `c-1` from the first suffix part gives positive parts of total

\[
 s-T_p-(c-1)=s-h+1=u.
\]

This proves the bijection (6), the empty cases, uniformity, and (7).

## 3. Exact offset translation; no extra lost digit from censoring

Write `B_p` for the numerator of the fixed actual prefix; `B_0=0`. Define

\[
 \Delta=3^{m-1}2^{-s}
 \bigl(3B_p+2^{T_p}-2^{h-1}\bigr).
\tag{9}
\]

**Theorem 2 (translated suffix law).** Under the bijection (6), the equality of dyadic rationals

\[
 \boxed{F_n(a)=F_m(b)+\Delta}
\tag{10}
\]

holds exactly. Hence the conditional law of the full offset, modulo every power of three, is a deterministic translate of the adjusted suffix-offset law at that modulus.

**Proof.** Let `t=s-T_p=u+c-1`. Affine composition gives

\[
 F_n(a)=3^m2^{-t}F_p(\alpha)+F_m(a_{p+1},\ldots,a_n).
\]

Changing only the first suffix valuation from `b_1` to `b_1+c-1` changes only the first term in its forward offset. That term has total exponent `u+c-1` instead of `u`. Therefore

\[
 F_m(a_{p+1},\ldots,a_n)
 =F_m(b)+3^{m-1}2^{-u}(2^{1-c}-1).
\]

Substitution of `F_p=2^(-T_p)B_p` and `u=s-h+1` gives (9)–(10).

In particular,

\[
 \Delta\in3^{m-1}\mathbb Z[1/2].
\tag{11}
\]

The laws agree without translation modulo `3^(m-1)`. At conductor `3^m`, censoring may add a nonzero fixed phase, but Fourier magnitudes and concentration bounds are unchanged. Thus **the guaranteed Fourier depth is all of `m` digits, rather than `m-1`**.

The phase distinction is exact:

- If `c` is odd, `Delta` belongs to `3^m Z[1/2]`.
- If `c` is even, `v_3(Delta)=m-1`.

Indeed `3B_p+2^(T_p)-2^(h-1)` is congruent modulo 3 to `2^(T_p)(1-2^(c-1))`.

### An exact rational restart

The same cut admits a direct state interpretation. Put

\[
 \zeta=\frac{2^{1-c}(3z_p+1)-1}{3}.
\tag{12}
\]

Then

\[
 \operatorname{Aff}_a(z)=\operatorname{Aff}_b(\zeta).
\tag{13}
\]

This follows already at the first remaining step from
`3*zeta+1=2^(1-c)(3*z_p+1)`; the later steps are unchanged. The number `2^(1-c)(3*z_p+1)` is a positive even integer, so `zeta` is positive and odd as a 2-adic rational, with denominator at most 3. It is an ordinary odd integer exactly when `c` is odd. This gives another explanation of the possible one-digit translation in (11), without converting the original fixed source into a random input.

## 4. Uniform Fourier and concentration after an arbitrarily rare cylinder event

Let `K` be a fixed compact interval in `(kappa,infinity)`, where `kappa=log_2(3)`. Suppose `E_h(z)` is nonempty and the **adjusted** mean satisfies

\[
 u/m=(s-h+1)/(n-p)\in K.
\tag{14}
\]

**Corollary 3.** For every `A>0`, uniformly in `n,s,h,z` satisfying these hypotheses, every `1<=k<=m`, and every `3` not dividing `xi`,

\[
 \boxed{
 \left|\mathbb E\left[
 e^{2\pi i\xi[F_n(a)]_{3^k}/3^k}\mid E_h(z)
 \right]\right|
 \le C_{A,K}k^{-A}.
 }
\tag{15}
\]

Furthermore,

\[
 \sup_{x\bmod3^k}
 \Pr([F_n(a)]_{3^k}=x\mid E_h(z))
 \le C_{A,K}k^{-A}.
\tag{16}
\]

For any fixed `B>=0`, the probability of any set of at most `k^B` residues is `O_(A,B,K)(k^(-A))` for every `A>0`.

**Proof.** Apply the existing fixed-total, all-conductor, and atom theorems directly to the uniform composition `b in C_(m,u)`. Translation by `Delta` multiplies Fourier coefficients by a unit-modulus factor and permutes residue classes. No division by (7) is involved.

The source event in (7) can be exponentially small. That does not weaken (15)–(16), because the conditional ensemble has been identified exactly. The constants are independent of the source residue and of the amount of probability discarded by the filter.

For the real affine endpoint from `z`,

\[
 \operatorname{Aff}_a(z)=3^n2^{-s}z+F_n(a)
\]

is also a fixed translation of `F_m(b)`, so the same conclusions hold for its residue distribution wherever reduction is defined. For `k<=m`, use the dyadic affine expression on the left; the restart `zeta` need not itself be 3-adically integral when `c` is even.

### A uniform guarantee for linearly many prescribed source bits

**Corollary 3a (linear source precision).** Fix `[a,b] subset (kappa,infinity)` and

\[
 0\le\delta<\min\{1,a-\kappa\}.
\]

Suppose `s/n in [a,b]` and `h>=1` is an integer with `h-1<=delta*n`. Then every odd source cylinder `E_h(z)` is nonempty, and uniformly over all its odd residues,

\[
 \left|\mathbb E[\chi_{k,\xi}(F_n)\mid E_h(z)]\right|
 \le C_{A,a,b,\delta}\,k^{-A}
 \qquad
 \left(1\le k\le\lfloor(1-\delta)n\rfloor,\quad3\nmid\xi\right).
\tag{16a}
\]

The same uniform range supports (16) and the polynomial-sized-set consequence. Thus specifying a fixed positive fraction of the source bits preserves a fixed positive fraction of the guaranteed ternary Fourier depth, even for source cylinders of exponentially small probability.

**Proof.** Since every valuation is positive, `p<=T_p<=h-1<=delta*n`. Consequently

\[
 m=n-p\ge(1-\delta)n,\qquad
 u=s-(h-1)\ge(a-\delta)n>\kappa n>n\ge m.
\]

In particular `p<n` and `u>=m`, so Theorem 1 proves nonemptiness for every odd cylinder. The assumptions also imply `h<=n<=s`, so the partial-filter theorem applies. Finally,

\[
 a-\delta\le\frac{u}{m}\le\frac{b}{1-\delta}.
\]

This is a fixed compact interval above `kappa`. Apply Corollary 3 to this interval and use `floor((1-delta)n)<=m`.

## 5. A uniform fractional-moment bound for fixed-total offsets

The next lemma supplies a quantitative obstruction to retaining arbitrarily large conductors after conditioning.

**Lemma 4 (uniform positive fractional moment).** For every compact `K subset (kappa,infinity)`, there are `theta in (0,1)` and `C_K<infinity` such that

\[
 \boxed{\quad
 \mathbb E_{\mathcal C_{m,u}}F_m^\theta\le C_K
 \qquad(u/m\in K).
 \quad}
\tag{17}
\]

Here `F_m` denotes the positive real dyadic offset, not its residue class.

### Proof

For independent geometric variables of mean `mu`, set

\[
 b_\mu(\theta)=\mathbb E_\mu2^{-\theta a}
 =\frac{2^{-\theta}}{\mu-(\mu-1)2^{-\theta}},
 \qquad r_\mu(\theta)=3^\theta b_\mu(\theta).
\]

At `theta=0`, `r_mu(0)=1`, and

\[
 \left.\frac{d}{d\theta}\log r_\mu(\theta)\right|_{\theta=0}
 =\log3-\mu\log2<0
\]

uniformly on `K`. Choose a fixed sufficiently small `theta in (0,1)` so that `sup_(mu in K) r_mu(theta)=rho_K<1`.

Write the reversed offset as

\[
 G_m=\sum_{j=1}^m3^{j-1}2^{-S_j}.
\]

Its law under `C_(m,u)` equals that of `F_m`. Subadditivity of `x^theta` gives

\[
 \mathbb E(G_m^\theta\mid S_m=u)
 \le\sum_{j=1}^m3^{\theta(j-1)}
       \mathbb E_\mu(2^{-\theta S_j}\mid S_m=u),
 \qquad\mu=u/m.
\tag{18}
\]

For every nonnegative variable `X` determined by the first `j` letters, independence gives

\[
 \mathbb E_\mu(X\mid S_m=u)
 \le\frac{\sup_v\Pr_\mu(S_{m-j}=v)}{\Pr_\mu(S_m=u)}
      \mathbb E_\mu X
 \ll_K\sqrt{\frac m{m-j}}\mathbb E_\mu X
\tag{19}
\]

when `j<m`. The maximum-mass and at-mean estimates are the uniform negative-binomial estimates already used in the renewal proof. Hence the ratio is uniformly bounded for `j<=m/2`. For `j>m/2`, including `j=m`, the cruder bound

\[
 \mathbb E_\mu(X\mid S_m=u)\ll_K\sqrt m\,\mathbb E_\mu X
\]

suffices. Insert these bounds in (18). The first half of the sum is bounded by a convergent geometric series `C sum rho_K^j`. The second half is bounded by

\[
 C_K\sqrt m\sum_{j>m/2}\rho_K^j,
\]

which is uniformly bounded as well. This proves (17). In particular, the square-root conditioning cost can be removed from the moment bound by splitting the sum at `m/2`.

## 6. The remaining division budget creates a genuine conductor barrier

For any `k>=1`, the primitive frequency `xi=2^u mod3^k` cancels the adjusted offset denominator:

\[
 e^{2\pi i\xi[F_m]_{3^k}/3^k}
 =e^{2\pi i B_m/3^k}
 =e^{2\pi i(2^u/3^k)F_m}.
\tag{20}
\]

The elementary inequality `|exp(2*pi*i*x)-1|<=2*pi*|x|^theta`, together with (17), gives

\[
 \boxed{
 \left|\mathbb E_{\mathcal C_{m,u}}
 e^{2\pi i\xi[F_m]_{3^k}/3^k}\right|
 \ge1-C_K\left(\frac{2^u}{3^k}\right)^\theta.
 }
\tag{21}
\]

The same lower bound holds for the conditional full offset `F_n | E_h(z)` because of the deterministic translation (10).

Thus if `u <= (kappa-delta)k` for some fixed `delta>0`, this coefficient's magnitude tends to one exponentially as `k` tends to infinity. The deterministic translation phase itself need not converge. Since `u/m>kappa`, this regime necessarily has `k>m`; it does not contradict Corollary 3. The estimate proves a genuine high-conductor obstruction governed by the **unspent division total `u`**, rather than merely a technical limitation of the proof.

### Explicit example with both means equal to two

Take `q>=1` and

\[
 z=1,\qquad n=4q,\quad s=8q,\quad h=2q+1.
\]

The source 1 has actual valuations all equal to 2. Hence `p=q`, `c=1`, `m=3q`, and `u=6q=2m`. Both the original mean `s/n` and the adjusted mean `u/m` equal 2. Nevertheless, at the full conductor `3^n=3^(4q)` and primitive frequency `xi=2^(6q)`, (21) gives

\[
 \left|\mathbb E[\chi_{n,\xi}(F_n)\mid E_h(1)]\right|
 \ge1-C\left(\frac{64}{81}\right)^{\theta q}
 \longrightarrow1.
\tag{22}
\]

Therefore retaining full-conductor primitive decay under arbitrary partial-source conditioning is false, even with a linear number of free letters and both means fixed at the standard geometric value.

For a fully explicit alternative, under independent `Geom(2)` letters, `E F_m=m/3`, and

\[
 \Pr(S_m=2m)=\tfrac12\binom{2m}{m}4^{-m}\ge\frac1{4\sqrt m}.
\]

The central binomial bound follows by induction from `(2m+1)^2>4m(m+1)`. Hence

\[
 |\mathbb E[\chi_{n,\xi}(F_n)\mid E_h(1)]|
 \ge1-\frac{8\pi}{3}m^{3/2}(64/81)^q.
\tag{23}
\]

The right side may be negative at small `q`, but tends to one. Equation (22) is stronger asymptotically; (23) exposes every constant without tracking the general local-mass constants.

For a finite certified instance, take `q=100`. Then `n=400`, `s=800`, `h=201`, `m=300`, and `u=600`. Using `pi<4` and `sqrt(m)<=m`, the companion checker verifies with rational arithmetic that

\[
 \frac{32}{3}\,300^2\left(\frac{64}{81}\right)^{100}<\frac1{10000}.
\]

Thus the conditional Fourier coefficient at the primitive frequency `2^600 mod3^400` has magnitude **strictly greater than `9999/10000`**. Both means equal two, and 300 adjusted suffix letters remain free.

## 7. Necessary boundary qualifications

1. **Censoring changes the mean.** The relevant total is `u=s-h+1`, not the unadjusted remaining total `s-T_p`. For odd `n`, take
   \[
   s=2n,\qquad h=n+1,\qquad z=(2^{n+1}-1)/3.
   \]
   Then `z` is an odd integer and its first valuation is exactly `h`. Thus `p=0` and `m=n`, but the filter leaves only `(n+1,1,...,1)`. Its adjusted total is `u=n`, so the mean is 1 and every Fourier coefficient has magnitude one. A growing nominal suffix length alone is insufficient.

2. **At full precision the ensemble collapses.** For `h=s+1`, the source filter is nonempty exactly when the actual first `n` valuations have total `s`. It then contains precisely that one word. The partial factorization theorem does not claim any smoothing at this endpoint.

3. **There may be no compatible word.** If `p>=n` or `u<m`, formula (6) has no positive composition. All conditional estimates are stated only for nonempty fibers.

4. **The retained depth need not be optimal.** We prove decay for every `k<=m` and failure whenever `2^u/3^k` is sufficiently small. The intervening range `m<k` with `3^k` not much larger than `2^u` is not classified by this argument.

5. **No actual-source typicality is inferred.** For a fixed seed, the actual infinite valuation sequence is deterministic. A partial cylinder averages over many extensions of its initial source bits; the exact integer is only one source in that cylinder. The theorem provides a genuine uniform ensemble estimate after arithmetic conditioning, but it does not select the actual completion or prove residual descent.

## 8. Relation to the arithmetic gap

The exact rare-event factorization is stronger than dividing a random-composition estimate by a polynomial-probability event. It continues to work after source conditioning of exponentially small probability, provided enough adjusted suffix and division budget remain. The price is explicit: the controllable three-adic conductor is limited by the remaining word and eventually by the remaining division total.

For the residual source, one can insert its actual initial parity prefix at any dyadic precision `h`, compute `p,c,m,u`, and obtain these estimates uniformly whenever `u/m` remains in a compact interval above `log_2 3`. What remains is an arithmetic argument about the one completion selected by all further source bits, or about a particular bad event before that information is exhausted. Equations (7), (10), and (21) quantify where an attempted transfer can gain information and where a blanket mixing assertion must fail.
