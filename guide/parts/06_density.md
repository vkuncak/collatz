# 6. Density, first passage, and information about a prescribed source

Statistical Collatz theorems establish substantial facts, but the probability space is part of every such theorem. A uniformly chosen starting integer, a uniformly chosen parity word, a composition with prescribed division total, and a particular Mersenne integer are different objects. This chapter develops the exact counting and conditioning statements needed to keep them separate. It also gives a concrete analytic research target which goes beyond the initial free-digit window.

We use the shortcut map $T$, write $\kappa=\log_2 3$, and continue the map after reaching $1$ when defining an infinite parity sequence. A first-descent assertion for a starting value greater than $1$ is unaffected by that convention.

## 6.1. Four meanings of “almost all”

For $E\subseteq\mathbb N_{>0}$, natural density and logarithmic density are

$$
d(E)=\lim_{X\to\infty}\frac{\#(E\cap[1,X])}{\lfloor X\rfloor},\qquad
d_{\log}(E)=\lim_{X\to\infty}\frac1{\log X}\sum_{\substack{n\le X\\n\in E}}\frac1n,
$$

when the limits exist. Natural density $\delta$ implies logarithmic density $\delta$: writing $A(t)=\delta t+o(t)$, summation by parts gives

$$
\sum_{n\le X,\ n\in E}\frac1n=\frac{A(X)}X+\int_1^X\frac{A(t)}{t^2}\,dt
=\delta\log X+o(\log X).
$$

A relative statement for finite samples $\mathcal A_b$ instead concerns $\#(E\cap\mathcal A_b)/\#\mathcal A_b$. It requires a theorem about those samples. An ambient density-one set may omit an entire sparse prescribed sequence.

There is also Haar probability on $\mathbb Z_2$, assigning each residue modulo $2^k$ mass $2^{-k}$. The parity conjugacy preserves these cylinder masses. Every single point has mass zero, so all ordinary integers together have Haar measure zero. An almost-everywhere theorem on $\mathbb Z_2$ consequently says nothing by itself about every positive integer.

A useful quantitative ambient hypothesis is

$$
\#([1,X]\setminus G)\le C X^{1-D},\qquad D>0.
\tag{6.1}
$$

For a progression of modulus $M$ containing about $X/M$ sample points, its relative exceptional proportion is bounded only by $O(MX^{-D})$. The dependence on $M$ becomes decisive when $M$ grows with the problem size.

## 6.2. Exact parity concentration and classical first descent

**Theorem D1 — finite parity sampling and density-one first descent.** For an integer $k\ge1$, among a complete residue system modulo $2^k$, the number $O_k$ of odd shortcut inputs has distribution $\operatorname{Bin}(k,1/2)$. For $u>0$,

$$
\Pr(O_k-k/2\ge u)\le e^{-2u^2/k},
\tag{6.2}
$$

and the same estimate holds for the lower tail. In particular, the set of positive integers having some strict first descent has natural density one.

**Proof.** The parity-residue bijection assigns exactly one residue to each length-$k$ binary word. Hence

$$
\mathbb E e^{\lambda(O_k-k/2)}=\cosh(\lambda/2)^k\le e^{k\lambda^2/8}.
$$

The inequality follows by integrating $(\log\cosh x)'=\tanh x\le x$ for $x\ge0$, and symmetry. Exponential Markov with $\lambda=4u/k$ proves (6.2).

For a transparent density argument one can use the weaker second-moment bound $\Pr(O_k>3k/5)\le25/k$, because the variance is $k/4$. A word $w$ of length $k$ has affine action

$$
T_w(n)=\frac{3^{O_k}n+\beta_w}{2^k},\qquad 0\le\beta_w\le3^k-2^k.
$$

If $O_k\le3k/5$, then $3^{O_k}<2^k$, since $3^3<2^5$. For $n\ge3^k$, the integer coefficient gap $2^k-3^{O_k}\ge1$ makes $T^k(n)<n$. Thus the number of starts at most $X$ without descent by time $k$ is at most

$$
3^k+\frac{25X}{k}+2^k.
\tag{6.3}
$$

For fixed $k$, divide by $X$ and let $X\to\infty$; then let $k\to\infty$. The upper density of integers without any finite descent is zero. $\square$

This reproduces a classical conclusion of Terras and Everett, not a proof of convergence for every input. Strong induction requires a descent certificate for **every** starting value; density one leaves exceptions. The elementary finite estimate also gives $O(X/\log X)$ exceptions with a suitable slowly growing $k$.

Sources: [Terras, 1976](https://doi.org/10.4064/aa-30-3-241-252), [Everett, 1977](https://doi.org/10.1016/0001-8708(77)90087-1), and the project's complete elementary development in [background_density.tex](../research_report/sections/background_density.tex).

## 6.3. A long initial ascent changes the sample law

For integers $b\ge1$ and $h$ with $0\le h\le b$, define the finite
long-ascent sample

$$
\mathcal A_{b,h}=\{n\in\mathbb Z_{>0}:2^b\le n<2^{b+1},\ n\equiv-1\pmod{2^h}\}.
$$

For these fixed $b,h$, put $N=2^{b-h}$. The members of
$\mathcal A_{b,h}$ are exactly

$$
n_a=2^h a-1,\qquad N<a\le2N.
$$

They have $h$ initial odd steps, with exact endpoint $T^h(n_a)=3^h a-1$. These steps may be the beginning of an even longer odd run.

**Theorem D2 — the sharp free-digit threshold.** For $h\le t\le b$, the odd count across this finite sample has the exact distribution

$$
O_t=h+\operatorname{Bin}(t-h,1/2).
\tag{6.4}
$$

Let $h=\lfloor\alpha b\rfloor$, with fixed $0\le\alpha<1$, and put

$$
\alpha_0=\frac2\kappa-1\simeq0.2618595071.
$$

If $\alpha<\alpha_0$, all but an exponentially small relative fraction satisfy $T^b(n)<n$. If $\alpha>\alpha_0$, only an exponentially small relative fraction have any descent by time $b$. No assertion at equality is included.

**Proof.** The parameter interval contains a complete residue system modulo $2^{b-h}$. Multiplication by the odd number $3^h$ permutes residues modulo every smaller power of two, so parity coding after the prescribed ascent proves (6.4).

For every shortcut path,

$$
T^t(n)=3^{O_t}\left(\frac n{2^t}+r_t\right),\qquad 0\le r_t<1.
\tag{6.5}
$$

When $\alpha<\alpha_0$, the mean $(b+h)/2$ lies below $b/\kappa$ by a fixed positive multiple of $b$. Equation (6.2) shows that, outside an exponentially small fraction, $O_b\le b/\kappa-\varepsilon b$ for some $\varepsilon>0$. Since $n\ge2^b$, (6.5) gives $T^b(n)/n\le2\cdot3^{O_b}/2^b<1$ for large $b$.

For $\alpha>\alpha_0$, descent at time $t$ requires $3^{O_t}<2^t$, since the additive term is nonnegative. For $h\le t\le b$ the mean exceeds $t/\kappa$ by

$$
\frac h2+t\left(\frac12-\frac1\kappa\right),
$$

whose minimum occurs at $t=b$ and is at least a positive constant times $b$ for large $b$. For $t>h$, the lower-tail bound and a union over at most $b$ times give exponential smallness. At $t=h$ the odd count is deterministic and descent is impossible; before $h$, the orbit is strictly increasing. $\square$

The next benchmark is $h=\lfloor b/3\rfloor$ and descent by $2b$. It deliberately crosses the range justified by free source digits. Recorded exhaustive samples have $699/4096$, $9518/65536$, and $146413/1048576$ failures at $b=18,24,30$, respectively. These are finite counts, not an asymptotic trend theorem. Their definitions and exact checking scope are in [LONG_ASCENT_TRANSFER.md](../research_directions/sufficient-set-mergers-2026-12-08/ascent/LONG_ASCENT_TRANSFER.md).

## 6.4. Ordered offsets and exact source conditioning

Fix a positive odd integer $y_0$. For every $j\ge1$, define its
actual odd-to-odd iteration recursively by

$$
a_j=v_2(3y_{j-1}+1),\qquad
y_j=\frac{3y_{j-1}+1}{2^{a_j}},
$$

and define cumulative valuation totals by $K_0=0$ and

$$
K_j=\sum_{i=1}^j a_i\qquad(j\ge1).
$$

More generally, let $m\ge1$ and let $(a_1,\ldots,a_m)$ be any word of
positive integers, whether or not it is the actual valuation word of a
source. Define $K_0=0$ and $K_j=\sum_{i=1}^j a_i$ for $1\le j\le m$,
and then define

$$
B_m=\sum_{j=1}^m3^{m-j}2^{K_{j-1}},\qquad F_m=2^{-K_m}B_m.
$$

Induction gives $2^{K_m}y_m=3^m y_0+B_m$. The total $K_m$ controls the multiplier; the ordered numerator $B_m$ controls the offset. Reordering valuations preserves the total and generally changes the orbit.

**Theorem D3 — exact source filter.** A positive composition $a_1+\cdots+a_m=s$ is the first $m$ exact valuations of a prescribed positive odd integer $y_0$ if and only if

$$
B_m\equiv2^s-3^m y_0\pmod{2^{s+1}}.
\tag{6.6}
$$

At most one composition with these fixed $y_0,m,s$ satisfies this condition.

**Proof.** An actual endpoint is odd, so $3^m y_0+B_m=2^s y_m$ gives (6.6). Conversely, for $j<m$, expand the final numerator modulo $2^{K_j+1}$. All terms after the first following offset vanish, yielding

$$
0\equiv3^{m-j}(3^j y_0+B_j)+3^{m-j-1}2^{K_j}
\pmod{2^{K_j+1}}.
$$

Since the power of three is odd, this forces $v_2(3^j y_0+B_j)=K_j$. The terminal equality of valuations follows from (6.6). Every $y_j=(3^j y_0+B_j)/2^{K_j}$ is therefore a positive odd integer, and $B_j=3B_{j-1}+2^{K_{j-1}}$ gives the required exact step. Uniqueness follows from deterministic iteration. $\square$

The extra bit matters: from $y_0=1$, the proposed one-letter word $a_1=1$ gives an integral even endpoint, whereas the actual valuation is two. Under the uniform composition law $\mathcal C_{m,s}$, complete source admissibility has probability either zero or $\binom{s-1}{m-1}^{-1}$. Conditional on success, the word is a point mass. Its Fourier coefficients have magnitude one. “Mixing after conditioning on the entire source” is therefore an impossible target.

**Theorem D4 — exact remaining randomness after a partial source filter.** Let $z$ be odd, with actual valuations $\alpha_i$ and totals $T_j$. Fix $1\le h\le s$ and require only

$$
3^m z+B_m\equiv0\pmod{2^h}.
$$

Set $p=\max\{j:T_j<h\}$, $c=h-T_p$, $\ell=m-p$, and $u=s-h+1$. The event is empty if $p\ge m$ or $u<\ell$. Otherwise its words are exactly

$$
(\alpha_1,\ldots,\alpha_p,b_1+c-1,b_2,\ldots,b_\ell),
\qquad b\in\mathcal C_{\ell,u},
\tag{6.7}
$$

and the adjusted suffix $b$ is uniform. The event's probability is

$$
\frac{\binom{s-h}{\ell-1}}{\binom{s-1}{m-1}}.
$$

**Proof.** At every formal checkpoint strictly before bit $h$, the same reduction used in D3 forces equality with the corresponding actual valuation. At the first unfinished checkpoint it forces only $a_{p+1}\ge c$. Conversely these completed valuations and that last inequality make the final numerator divisible by $2^h$. Subtracting $c-1$ from the first remaining part leaves a positive composition of total $s-T_p-c+1=s-h+1$. This is a bijection, proving uniformity and the count. $\square$

The complete offset is the suffix offset plus a deterministic translation. Thus Fourier **magnitudes** can be transferred through surviving suffix conductors without dividing by the possibly tiny source-cylinder probability. The full formulas and rational restart are in [PARTIAL_SOURCE_CONDITIONING.md](../research_directions/source-conditioned-offsets/PARTIAL_SOURCE_CONDITIONING.md).

## 6.5. What the renewal and real-offset theorems establish

**Theorem D5 — inherited fixed-total cancellation, with its scope.** For a compact $K\subset(\kappa,\infty)$ and every fixed $A>0$, the uniform composition law on $\mathcal C_{m,s}$ satisfies

$$
\left|\mathbb E\exp\left(\frac{2\pi i\xi[F_m]_{3^m}}{3^m}\right)\right|
\le C_{A,K}m^{-A},\qquad s/m\in K,\quad3\nmid\xi.
\tag{6.8}
$$

For even $m$, the conclusion survives conditioning on events determined by consecutive pair totals and having probability at least a fixed inverse power of $m$.

**Proof outline; the complete renewal proof is a separate project result.** Independent geometric letters of mean $s/m$, conditioned on their total, give exactly the uniform composition law. The conditioning event has probability comparable to $m^{-1/2}$. Given a pair total, its internal splits stay uniform; total three supplies the two splits whose character contributions cancel. A nonnegative damping majorant, using the positive drift $s/m>\kappa$, decays faster than any fixed inverse power. Conditioning this nonnegative bound costs a polynomial factor. One cannot instead divide an arbitrary oscillatory expectation by an event probability. The project proves the uniform renewal estimates explicitly, adapting the mechanism in [Tao, Section 7](https://arxiv.org/html/1909.03562v7#S7); see [UNIFORM_RENEWAL_PROOF.md](../research_directions/first-passage-offsets/UNIFORM_RENEWAL_PROOF.md).

First-passage constraints can be imposed carefully. For $m=2J$, the pair-total bridge conditions $K_{2j}\le js/J$ hold with probability at least $1/J$: rotate the pairs to start after a maximum of their centered partial sums. This preserves the splits required by the damping proof. With $y_0\ge N\ge m$, $s=\lfloor\kappa m+\log_2(y_0/N)\rfloor+2$, and $s/m\ge32/17$, the report proves first passage below $N$ during the last ten odd checkpoints of every such **real affine** bridge. Positivity of offsets proves survival earlier; the exact product of $(1+1/(3y_j))$ bounds the final additive correction. Integer admissibility is an additional premise. Conditioning on the unrestricted first-passage event need not preserve pair splits. See [PAIRED_BRIDGES.md](../research_directions/first-passage-offsets/PAIRED_BRIDGES.md).

Several limits are proved, not just suspected:

- Primitive Fourier decay does not imply fine-scale total-variation mixing. The composition law has at most $\binom{s-1}{m-1}$ atoms. Smoothing over a subgroup of size $3^{m-k}$ leaves distance at least $1-\binom{s-1}{m-1}/3^{m-k}$. At $m=5q,s=8q,k=\lfloor q/10\rfloor$, this tends to one even though $s/m>\kappa$.
- At low means, $m\le s\le21m/20$, a specified primitive coefficient is at least $1-4\pi/17>1/17$. A uniform extension into that region is false.
- After a partial source filter, cancellation extends through the remaining suffix length, with further logarithmic extensions proved. It need not survive the original full conductor: a recorded mean-two example retains 300 suffix valuations and still has a full-conductor coefficient exceeding $0.9999$.

The real offsets have a different limiting law. For independent positive geometric $A_i$ of mean $\mu>\kappa$,

$$
F_\mu=\sum_{j\ge1}3^{j-1}2^{-(A_1+\cdots+A_j)}
$$

is finite almost surely. The project proves non-atomicity, bounded fractional moments uniformly on compact mean intervals, and characteristic-function approximation of fixed-total offsets with error $O(\log^2 m/m)$ on bounded real-frequency windows. Its exact positive-moment condition is

$$
\mathbb E F_\mu^t<\infty
\quad\Longleftrightarrow\quad
\frac{3^t}{1+\mu(2^t-1)}<1.
$$

In particular $F_2$ has infinite mean. By contrast, the mean-two **fixed-total finite** ensemble satisfies $\mathbb E F_m=(\sqrt\pi/2)\sqrt m-1+O(m^{-1/2})$, while the unconditioned finite geometric ensemble has mean $m/3$. These distinct averages are compatible. They should not be substituted for one another in experiments or source estimates.

Exact-source representatives, normalized by their full dyadic period, also have interval discrepancy smaller than every fixed inverse power of the length. General partial filtering gives a wrapped coordinate; unwrapped equidistribution is proved for logarithmic source precision. These are additive error bounds for large ensembles. They do not exclude one word in an exponentially large fiber. Full statements, real-frequency resonances and conductor boundaries are in [source-conditioned-offsets](../research_directions/source-conditioned-offsets/README.md) and [source-height-gap](../research_directions/source-height-gap/README.md). The latter's height selector and original-target correction are developed in Chapter 5.

## 6.6. An elementary exponential descent theorem for an ensemble

The analytic distribution results are stronger machinery than needed for one useful almost-all conclusion.

**Theorem D6 — descent of least exact source representatives.** Choose $a\in\mathcal C_{m,s}$ uniformly with $s/m\in K=[\mu_-,\mu_+]\subset(\kappa,\infty)$. Let $R$ be the least positive odd representative selected by (6.6), and $Y=(3^mR+B_m)/2^s$. Then

$$
\Pr(Y\ge R)\le
\frac{\left\lfloor(Q+1)/2\right\rfloor}{\binom{s-1}{m-1}},
\qquad
Q=\frac{(3/2)^m-1}{1-3^m/2^s},
\tag{6.9}
$$

and this is at most $C_K m e^{-\beta_K m}$, where

$$
\beta_K=H(\mu_-)-\log(3/2)>0,
\qquad H(\mu)=\mu\log\mu-(\mu-1)\log(\mu-1).
$$

**Proof.** Each suffix has at least one division per letter, so

$$
F_m\le\sum_{r=0}^{m-1}\frac{3^r}{2^{r+1}}=(3/2)^m-1.
$$

Since $Y=\lambda R+F_m$, $\lambda=3^m/2^s<1$, failure implies $R\le Q$. Different words have different least source representatives, by deterministic valuation uniqueness. At most $\lfloor(Q+1)/2\rfloor$ positive odd representatives can fail, proving (6.9).

For an explicit rate, the modal probability of a binomial distribution with $s$ trials and success probability $m/s$ is at least $1/(s+1)$. Its mode is $m$, giving

$$
\binom{s-1}{m-1}\ge\frac{e^{mH(s/m)}}{(s/m)(s+1)}.
$$

Also $\lambda\le3/2^{\mu_-}<1$. Divide the bounds and use that $H$ is increasing. Positivity of $\beta_K$ follows already from $\kappa>3/2$ and $H(3/2)-\log(3/2)=\tfrac12\log3$. $\square$

The exact partial-fiber mass extends the result to logarithmically many prescribed source bits, and to a sufficiently small linear number. The source remains the least representative assigned to each completion, not a fixed externally prescribed integer. This is why the exponential conclusion does not settle the residual family. See [EXACT_SOURCE_DESCENT.md](../research_directions/source-conditioned-offsets/EXACT_SOURCE_DESCENT.md).

## 6.7. Published almost-all theorems and the quantitative transfer obstruction

[Tao's Theorem 1.3](https://arxiv.org/html/1909.03562v7#S1) states that, for every $f(n)\to\infty$, the orbit minimum is less than $f(n)$ for logarithmically almost all starting integers. Replacing $f$ by the constant two is not permitted. The theorem supplies neither a uniform deadline nor a relative estimate on our sparse family.

[Inselmann's Theorem 1.1](https://arxiv.org/html/2402.03276v3#S1) gives the approximation $(\sqrt3/2)^t m^{1\pm\epsilon}$ simultaneously through $t\le\log_2 m/(1-\log_2\sqrt3)$ on a natural-density-one set. Lemma 2.13 transfers an exceptional exponent $D$ to simultaneous progressions $3^kM+i$ when $k\le\eta\log_3M$ and $\eta<D/(2-D)$; the resulting exponent is $D(1+\eta)-2\eta$. Its quantified hypotheses cannot be replaced by density one.

**Theorem D7 — an obstruction to the direct ambient transfer for the long-ascent target.** For $h=\lfloor b/3\rfloor$, the sufficient growth error is

$$
0<\epsilon<\epsilon_0=\frac{12-7\kappa}{2(2+\kappa)}\simeq0.1262583.
$$

Single-translate ambient counting requires $D>\kappa/(2+\kappa)\simeq0.4421141$. But any good set satisfying

$$
T^t(m)\le C_0(\sqrt3/2)^t m^{1+\epsilon}
\quad(0\le t\le\lfloor\log_2m\rfloor)
$$

and (6.1), with a fixed $C_0>0$, must satisfy $D\le2\epsilon/\kappa$. These conditions are incompatible in the displayed error range. The desired deadline estimate would have to hold at $q=2b-h$, which is longer than the displayed window: $q/\log_2m_a\to5/(2+\kappa)\simeq1.3947$. The shorter window is used only to prove the obstruction. Any proposed uniform envelope extending to the required deadline includes it and therefore inherits the obstruction.

**Proof.** The post-ascent starts have size $m_a=2^{Ab+O(1)}$, $A=(2+\kappa)/3$, while the sample has size $2^{2b/3+O(1)}$. An ambient bound gives relative error

$$
O\left(2^{[A(1-D)-2/3]b}\right),
$$

which decays only above the stated $D$ threshold. At remaining time $q=2b-h$, the proposed growth estimate gives

$$
\log_2(T^q(m_a)/n_a)
\le\left(\frac{7\kappa-12}{6}+\epsilon A\right)b+O(1),
$$

yielding $\epsilon_0$.

For the upper bound on $D$, fix $\theta>2\epsilon/\kappa$, $\theta<1$. Among $m\in[2^B,2^{B+1})$, the $2^{B-\lfloor\theta B\rfloor}$ starts congruent to $-1$ modulo $2^{\lfloor\theta B\rfloor}$ have that many initial odd steps. At their final odd step, the ratio of the actual value to the proposed envelope grows at least as a constant times $2^{(\kappa\theta/2-\epsilon)B}$. All these starts eventually violate the envelope. Comparing their count with $O(2^{(1-D)B})$ forces $D\le\theta$, and then $D\le2\epsilon/\kappa$. For $\epsilon<\epsilon_0$ the upper bound is below $0.1593203$. $\square$

The simultaneous Lemma 2.13 application requires the still stronger $D>2\kappa/(2+\kappa)\simeq0.8842282$. D7 rules out this particular all-time ambient strategy, not the proposed relative theorem or every possible use of Inselmann's methods.

## 6.8. A source-specific tail criterion for descent by time $2b$

The following implication was isolated in the strategy assessment. Theorem D13 below establishes its tail hypothesis without assuming independence beyond time $b$.

**Theorem D8 — a sufficient relative tail or exponential-moment estimate.** Let $h=\lfloor b/3\rfloor$, $N=2^{b-h}$, $q=2b-h$, and let $R_a$ count odd inputs during the first $q$ steps from $m_a=3^h a-1$, $N<a\le2N$. Put

$$
\eta_* =2/\kappa-7/6\simeq0.0951928405,
\qquad E_b=\frac{2b}{3\kappa\,2^b\ln2}.
$$

Failure to descend below $n_a=2^h a-1$ by time $2b$ implies

$$
R_a-q/2\ge\eta_*b-E_b.
\tag{6.10}
$$

Thus, for any fixed $0<\delta<\eta_*$, an estimate

$$
\#\{a:R_a-q/2\ge\delta b\}=o(N)
\tag{6.11}
$$

would prove relative density-one descent by $2b$. More strongly, suppose $\lambda>0$, $C>0$ and $c<\lambda\eta_*$ are fixed constants independent of $b$. If

$$
\frac1N\sum_a e^{\lambda(R_a-q/2)}\le C e^{cb},
\qquad c<\lambda\eta_*,
\tag{6.12}
$$

then the failure fraction is at most $C e^{-(\lambda\eta_*-c)b+\lambda E_b}$.

**Proof.** On failure every iterate $n_j$ is at least $n_a$. Multiplying the exact step ratios gives

$$
0\le\log_2(T^{2b}(n_a)/n_a)
\le\kappa(h+R_a)-2b+\frac{2b}{3n_a\ln2}.
$$

The error bound uses $\log(1+u)\le u$ on each odd-step correction $1+1/(3n_j)$. Since $n_a\ge2^b$,

$$
R_a-q/2\ge\eta_*b+\frac{b/3-h}{2}-E_b\ge\eta_*b-E_b.
$$

This proves (6.10) and the implication from (6.11). Applying exponential Markov to (6.12) proves the final bound. $\square$

For example, the **unproved** estimate (6.12) with $\lambda=0.2$ and $c=0.01$ would give decay rate approximately $0.0090385681b$. The theorem proves the implication, not this moment estimate. A valid relative estimate could leave every individual Mersenne input exceptional.

An earlier cut helps explain the proof of (6.11). At $t_0=b-\ell\ge h$, each parity cylinder has inputs $n=a_w+2^{t_0}r$ and images

$$
T^{t_0}(n)=c_w+3^{o_w}r,
$$

over an interval of $2^\ell$ parameters. No previous descent imposes linear inequalities in $r$, leaving an exact, possibly empty, interval. Retain each interval, its original source expression, and its prefix odd-count weight. Theorem D12 uses a short-block discrepancy estimate on affine progressions. A single interval supplies only $\ell$ additional free bits, ending again at time $b$. Cutting earlier alone does not extend the independent-bit window.

## 6.9. Densities of certificate families and the interpretation of experiments

**Theorem D9 — a sufficient condition for summing infinitely many cylinder densities.** Suppose disjoint canonical parity cylinders $C_g$ have depths $K_g$, and each accepted family $U_g$ satisfies $C_g\cap[L_g,\infty)\subseteq U_g\subseteq C_g$. Suppose all but finitely many $C_g$ lie in a finite residue cover $V_k$, with $d(V_k)\to0$. Then

$$
d\left(\bigcup_gU_g\right)=\sum_g2^{-K_g}.
$$

**Proof.** Finite subunions have their exact density sums. Omitted cylinders have upper density at most $d(V_k)$. The cutoff exceptions in the retained finite subunion are finite; all other exceptions lie in $V_k$. Let $k\to\infty$. $\square$

The final hypothesis is essential: an infinite union of finite exception sets can be large. The repository supplies explicit covers, for example words avoiding $00$ have cylinder mass at most $(3/4)^{\lfloor k/2\rfloor}$. This supports exact densities of named terminal-ladder, multi-burst and connector subsets, with rational numerical enclosures. They measure additional first-descent coverage of specified selectors, not the density of divergent orbits; nested families must not be added twice. See [density.tex](../research_report/sections/density.tex).

There are also proved limitations. The complete one-odd-run inverse template covers a set of odd targets congruent to one modulo three with absolute natural density at most $79/1404$. Its complement in that ambient residue class has density at least $155/1404$. For Mersenne exponents the report separately controls the number of active rules and proves a positive lower density of missed exponents. A bare sum of cylinder weights would not justify that second infinite-union statement. See [inverse_density.tex](../research_report/sections/inverse_density.tex).

Finite trajectory tables, numerical Fourier averages, scatter plots, and branch-frequency summaries are useful controls and conjecture generators. Their evidential content is their stated sample and stopping rule. Exact rational density enclosures become theorems only through a proved remainder estimate; a floating average is illustrative. Likewise, many scattered occurrences of a favorable phase pattern do not imply the estimate for one long initial block: order affects both offsets and accumulated size. Chapter 5 treats the project's explicit scattered-switch countermodels. The next sections prove the required relative bound and distinguish it from a statement about one specified source.

## Coalescence of two affine starts

The question in Chapters 4 and 5 is whether two trajectories meet. At a fixed tail clock $n$, the stronger test of **identical equality on a binary class** makes this a counting problem. Two affine expressions agree on a whole class exactly when both slopes and both intercepts agree. A single accidental equality need not pass this test.

**Theorem D10 (affine coalescence).** Let $d\ge0$ and $b$ be integers. Write $p_n$ for the fraction of classes $X\bmod2^n$ on which $T^nX=T^n(3^dX+b)$ fails to hold identically. For $n\ge1$,

$$
p_n\le C\frac{1+d+\log(1+|b|)}{\sqrt n}.
$$

Unless $(d,b)=(0,0)$ we also have $p_n\ge c/\sqrt n$, with absolute positive $C,c$. Among any $M\ge2$ consecutive terms of an odd-step progression, at most $O(M(1+d+\log(1+|b|))/\sqrt{\log M})$ fail the test at $\lfloor\log_2 M\rfloor$. Use positive starts for the orbit interpretation.

**Where the square root comes from.** Reveal the binary digits of $X$ from low to high. After each step the two states are affine functions of the unused digits with odd slopes $3^i,3^j$. Sort by exponent and write $Q=3^D P+B$ with $D=|i-j|$, $H=|B|/3^D$. Both parities are individually fair, but their relation is already known. When $D>0$, an even $B$ keeps $D$ unchanged. An odd $B$ moves it up or down by one with equal probability. Ignoring waits gives a symmetric walk until it first hits zero.

The waiting time through the next move at level $k>0$ has conditional mean at most $w_k=v_2(3^k-1)+2$, since waiting for $s$ equal parities requires $(3^k-1)P+B\equiv0\bmod 2^s$. We have $\sum_{k\le m}w_k\le5m$. From $d>0$ the embedded walk visits $k$ an expected $2\min(d,k)$ times before zero. Stop at zero or $m=\lceil\sqrt n\rceil$. Reaching $m$ first costs probability $d/m$ when $d<m$. Hence the expected time truncated at $n$ to hit zero is $O(d\sqrt n)$, and a return from zero costs $O(\sqrt n)$ after truncation.

**Equal slopes still leave an intercept.** Let $\lambda=(1+\sqrt3)/(2\sqrt2)<1$, choose $\lambda<q<1$, and put $V=q^D\sqrt H$. The two parity cases give

$$
\mathbb E(V'\mid\text{past})\le (\lambda/q)V+q^{D-1}.
$$

The expected additive cost until a return is bounded by $q^{-1}+\sum_{k\ge1}2kw_kq^{k-1}<\infty$. The weight $q^D$ is crucial because the untruncated return time can have infinite mean. At returns, $\sqrt{|B|}$ therefore has a contracting conditional expectation up to an absolute additive constant. Applying the logarithm to one plus this quantity gives a uniformly negative expected increment outside a finite set.

At a tie orient the pair as $P,P+b'$ with $b'>0$. For even $b'$ take $P$ even to halve the offset. For $b'\equiv3\bmod4$ two suitable digits reduce it to $(3b'-1)/4$. For $b'\equiv1\bmod4$, $b'>1$, they reduce it to $(3b'+1)/4$. Finally $8u+4$ and $8u+5$ both reach $3u+2$ in three steps. Thus from the finite set a bounded number of returns gives a uniformly positive chance of absorption. The drift controls the expected cost of a failed attempt. The [stopped expectation calculation](../research_directions/affine-coalescence-2026-12-12/COALESCENCE.md) gives $O(1+\log(1+|b|))$ expected further returns.

Truncating each excursion at $n$ now proves the upper bound. For the lower bound, the embedded walk from one avoids zero for $n$ moves with probability $2^{-n}\binom{n}{\lfloor n/2\rfloor}$ by reflection. At zero with nonzero offset the pair must first leave for level one after stripping the offset's powers of two. Finally each class occurs at most twice among $M$ consecutive terms at depth $\lfloor\log_2 M\rfloor$. This transfers the estimate to ordinary integers. Chapter 5 proves a separate transfer for the much thinner Mersenne sequence.

**Corollary D11 (an ascent of arbitrary length).** For $h\ge10$, $x=2^ha-1\in S$, $a>0$, a smaller member is

$$
y=4(2^{h-9}a-1)=(x+1)/128-4 .
$$

Among $M$ consecutive choices of $a$ in the resulting progression modulo 27, all but $O(M/\sqrt{\log M})$ merge with $y$ by source time $h+\lfloor\log_2 M\rfloor$, uniformly in $h$.

**Proof.** Since $2^9\equiv-1\bmod27$, the expression in parentheses is 5 modulo 27. Halve $y$ twice, then take $h-9$ odd steps. At clocks $h-7$ and $h$ the states are $X=3^{h-9}a-1$ and $3^9X+3^9-1$. The step of $X$ is odd, so D10 applies. $\square$

On the long-ascent sample intersected with $S$ this gives failure fraction $O(1/\sqrt{b-h})$ by time $b$ when $b-h\to\infty$. On the entire sample the same estimate holds using $2^{h-1}a-1$ and gap one. When $h=\lfloor b/3\rfloor$, direct descent by $b$ is exponentially rare. A merger can already have succeeded.

## Going beyond the freely varying digits

After an initial word of length $h$ with $p$ odd inputs on $x=x_0+2^ha$, the endpoint has the form $m=3^pa+c$. Varying $a$ over $2^\ell$ consecutive integers gives exactly $\ell$ freely distributed parity digits. What permits estimates on a longer tail is an arithmetic bound for a **short later block**, averaged over the original interval of parameters. Put $\Delta=1-\kappa/2$.

**Theorem D12 (uniform progression estimate).** Fix $C,\rho>0$. For nonnegative integers $p,\ell,F\le Cb$ assume

$$
\ell\ge\rho b,\qquad \ell+\kappa p-\Delta F\ge\rho b.
$$

Let $m=3^pa+c$ be positive throughout any $2^\ell$ consecutive integer parameters $a$, with arbitrary common integer $c$. For any fixed $\delta,\zeta>0$, outside a relative fraction $O(e^{-c_0b})$ with $c_0>0$, simultaneously for $0\le t\le F$,

$$
|o_t(m)-t/2|<\delta b,\qquad
0\le T^t m-3^{o_t(m)}m/2^t\le2^{\zeta b}.
$$

The constants are uniform in the translate and the parameter interval. The threshold is ineffective.

**The arithmetic step.** Write $N=2^\ell$, $Q=2^s$ and $\alpha=3^u/2^{t+s}$, where $t,s\ge1$, $u\ge0$, and all exponents are $O(b)$. Suppose for fixed $\gamma>0$ that

$$
s\le\ell-\gamma b,\qquad t+s\le\ell+\kappa u-\gamma b .
$$

Every arc of length $1/Q$ contains at most $8N/Q$ of the fractional parts $\{\alpha a+\beta\}$ for all large $b$, uniformly in the shift. To see why, suppose $1\le l\le Q$ and $|\alpha l-r|\le1/N$ for an integer $r$. Then $r>0$ by the second margin. Put $X=3^u l$, $Y=2^{t+s}r$. They differ since $l<2^{t+s}$. The product for $X,X-Y$ at infinity and the coordinate forms at two and three satisfies

$$
|X|\,|X-Y|\,|XY|_2\,|XY|_3\le l/N\le2^{-\gamma b}.
$$

The height is at most exponential in $b$. The [rational Subspace Theorem](../research_report/sections/paper173_algebra.tex) forces finitely many possible lines. Along unbounded violations $Y/X\to1$, forcing the excluded line $Y=X$. Dirichlet approximation therefore gives a reduced denominator $Q<l\le N$ with error at most $1/(Nl)$. Absorb the interval start into the shift. The rational grid moves each point by at most $1/l$, giving at most $(N/l+1)(l/Q+3)\le8N/Q$ hits.

**Counting a later block.** Let $j=o_t(m)$. If the past word has maximum suffix log multiplier $W\le R$, the additive correction to $3^j m/2^t$ is at most $t2^R$. A specified next word of length $s$ prescribes the endpoint modulo $2^s$. Divide by $2^s$ and use the arc estimate with $u=p+j$. For a bad set $\mathcal B$ of such words the proportion of the original sample retained so far and now failing is at most

$$
8(t+1)(2+t2^R)\,|\mathcal B|/2^s.
$$

The factor $t+1$ counts odd totals. For each total we enlarge the count to the original interval, avoiding a sum over past words. At $t=0$ ordinary parity coding applies.

**Iterating without an independence assumption.** Use a fixed number $J$ of blocks of length at most $\lfloor\rho b/4\rfloor$. Keep all prefix deviations within $\beta b$ on each block with $J\beta<\min(\delta,\rho/(4\kappa))$. This preserves both arithmetic margins with $\gamma=\rho/2$. Starting at $R_0=0$, prescribe $R_{i+1}=2R_i+rb$ and require the suffix bound $R_i+rb$ on **every prefix** of block $i+1$. Suffix log multipliers are subadditive under concatenation. For a fixed suffix the mean multiplier over binary words is one. Markov and a union bound therefore give an exponentially small tail in the permitted suffix bound. Combining this with Hoeffding's prefix bound, the loss at stage $i+1$ is at most

$$
\operatorname{poly}(b)\left(2^{-rb}+2^{R_i}e^{-2\beta^2 b/C}\right).
$$

Choose $r>0$ so small that $(2^J-1)r<\min(\zeta/2,\beta^2/(C\ln2))$. The sum is exponentially small, and $t2^{R_J}\le2^{\zeta b}$ eventually. This proves D12. [Report §61](../research_report/sections/december_descent.tex) records the full argument.

## The relative descent question is settled

**Theorem D13 (first descent on the specified sample).** In Theorem D8, (6.11) holds with $O(Ne^{-c_0 b})$ in place of $o(N)$ for each fixed $\delta>0$. Outside an exponentially small relative exception, $T^{2b}n_a<n_a$. For every fixed $\epsilon>0$, the first descent time $\tau$, set to infinity on failure, satisfies

$$
\left|\tau(n_a)-\frac{\kappa}{2-\kappa}h\right|\le\epsilon b
$$

with an exponentially small relative exception. Thus the center of $\tau/b$ is about $1.273$.

**Proof.** Use $p=h$, $\ell=b-h$, $F=2b-h$, $c=-1$. The second margin in D12 is $(7\kappa-6)b/6+O(1)$, so $\rho=1/2$ works eventually. This proves (6.11). For the first descent take $\zeta=1/2$. The initial $h$ steps strictly increase. After those steps the leading term divided by the **original** source has base-two logarithm

$$
(\kappa-1)h-\Delta t+O(1)\ \pm\ \kappa\delta b,\qquad 0\le t\le F.
$$

The additive correction to the ratio is between zero and $2^{-b/2}$. Choose $\delta$ small relative to $\epsilon$. Before the lower edge of the window the ratio exceeds one, and by the upper edge it is below one. Adding the initial $h$ steps to the crossing time gives the stated center. At $F$ the ratio is exponentially small. $\square$

For any fixed $0<\alpha<1$, the concentration statement extends to $h=\lfloor\alpha b\rfloor$ by choosing $F$ just beyond $(\kappa-1)h/\Delta$. The $2b$ deadline above concerns $\alpha=1/3$. Restricting to $S$ costs a bounded factor in relative density. An endpoint below $n_a/2^{17}$ then lifts into $S$ by at most 17 doublings. No such estimate follows for a single prescribed Mersenne input from D12, since it has no free parameter interval. The [research proof](../research_directions/affine-coalescence-2026-12-12/DESCENT.md) also explains the uniformity when $\alpha$ stays in a compact subinterval of $(0,1)$.

## What can be achieved by changing a sparse set of steps?

Vasilyev's [Question 7.12](https://arxiv.org/pdf/2611.20344v2#page=33) separates two tasks. One asks for a periodic choice with small change density that contracts on every cycle of its residue graph. The other asks for one change set of density zero whose modified trajectories all reach 1 or at least stay bounded.

**Theorem D14 (two modifications verified in Lean).** Both tasks have affirmative answers using only changes at odd inputs. In both constructions the new step at a changed input is $(x+1)/2$.

For the first task fix $k\ge1$. Remove every up-step whose ordinary shortcut prefixes obey $317o_j\ge200j$ for every $1\le j\le k$. The parities depend only on the residue modulo $2^k$. At most a fraction $2^{-k/20}$ of all residues are changed. From any unchanged residue consider the **first** negative score. The remaining suffix from each earlier position also has negative score, so that position is unchanged. This works for every lift since the remaining binary digits determine the suffix parities. Thus every graph path has a negative prefix within $k$ steps. Repeating an expanding cycle would contradict this via successive negative prefixes. The formal proof also bounds every eventual orbit by $6^k$.

For global convergence use actual integer values. Change $x\ge2$ if the ordinary shortcut values through $\lfloor\log_2 x\rfloor$ steps all stay at least $x$. Every changed input drops immediately. For any other $x\ge2$ let $t$ be its first drop. At every earlier position $y\ge x$ the remaining time is at most $\lfloor\log_2 y\rfloor$ and the same endpoint is below $y$. Thus none of the steps through the drop is changed. Strong induction gives convergence. For example, the modified orbit from 27 begins

$$
 27\to14\to7\to4\to2\to1 .
$$

Lean bounds the changes by $7H^{19/20}$ in every interval of length $H$. For the original map a trajectory avoiding one must keep encountering changes because each tail attains a minimum. After a changed input the original and modified trajectories separate. This explains why convergence for the modified map leaves the main question open.

The [Lean proofs and reproduction commands](../lean/MODIFICATION.md) cover both constructions. A separate [ordinary argument](../research_report/sections/landing_modify.tex) using the exact multiplier test, a ballot count and disjoint cycles gives the optimal periodic change density up to constants,

$$
 \Theta\left(2^{-(1-\theta)k}/k^{3/2}\right),
 \qquad \theta=H_2(\log_3 2)=0.949955527\ldots .
$$

Here $H_2$ is binary entropy. The same ballot count on **reversed** ternary histories improves the earlier asymptotic cover by a factor of the depth. [Report §69](../research_report/sections/landing_ballot.tex) separates that refinement from the practical test of S32.

## Why counting both sides of a visit helps

A length-$s$ word determines one binary class of starts. If it has $v$ odd inputs it also determines one ternary class of endpoints modulo $3^v$. These facts apply to the **same** intermediate value when we inspect a past word ending there and a future word beginning there. We cannot multiply the two densities as if the events were independent.

**Theorem D15 (common-time images).** Put $p=\theta-10^{-10}$ and $K=10^{11}$. For every interval $I$ of $4^s$ consecutive positive integers,

$$
 |T^{Ks}(I)|=O(4^{ps}).
$$

As a consequence the number of distinct values of any one orbit in any $H$ consecutive integers is $O(H^p)$, uniformly in the orbit and the location. The estimate is an ordinary proof and the constant is ineffective.

**Main idea.** Write $\rho=\log_3 2$. If a prefix of length $t\le3s$ has substantially fewer than $\rho t$ odd steps, group inputs by $t$ and the odd count. The common slope maps each group into a shorter interval. This pays for induction. If the first $s$ or $2s$ steps have substantially more than the target and there was no deficit, a weighted binomial estimate already gives a strict saving.

What remains is a visit $y=T^s x$ with a nearly balanced past and future. The [two-sided bound](../research_report/sections/landing_energy.tex) counts such $y$ on a slightly shorter scale $b$. Write $y=u+2^b v$. For fixed low bits $u$, the past restricts $v$ modulo a power of three and the future restricts it modulo $2^b$. The difference of the two shifts has small multiplicity by the $p$-adic Subspace Theorem. To control average overlap, count quadruples of permitted binary residues with the same pair sum. At each bit, three lifted parities determine the fourth. This saves a fixed power. [Report §73](../research_report/sections/landing_images.tex) puts the three cases together.

The passage to a single orbit is important. On an orbit without repetitions an iterate is injective. It also permutes each cycle. If an orbit has a preperiod, discard at most its last $Ks$ preperiodic states before comparing images. The remaining preperiodic states land injectively outside the cycle.

## Two new return tests

**Corollary D16 (sparser mandatory visits).** Two decidable subsets of $\mathcal A$ are each visited infinitely often by every index orbit avoiding zero.

| Set | Candidate bound | Time to one or a visit |
|---|---|---|
| $\mathcal J$ | $O(H^{\theta-9\cdot10^{-11}})$ up to $H$ | $O(1+\log x)$ shortcut steps |
| $\mathcal U$ | $O(H^{\theta-10^{-12}})$ in any interval of length $H$ | Finite |

**Compute the first set.** For a seed $x\ge2$ put $s=\lceil\log_4 x\rceil$ and $b=\lfloor s/10^{11}\rfloor$. Run $3s$ steps, then take the first later adaptive visit. Stop if 1 is reached. Require $2^b w\ge x$ at every one of the first $3s$ steps and at the selected visit. Keep the output index. Only finitely many seeds can contribute a given output because $x/2^b$ tends to infinity. A failed guard gives a smaller seed at which to restart. At large scales its bit length falls by a fixed fraction. The [full argument](../research_report/sections/landing_seed.tex) uses the short image estimate from D15.

For example, follow the original indices

$$
 69\to117\to198\to167\to188.
$$

The first two intermediate indices are adaptive but fail the new test. The least witnessing seeds for 69 and 188 are 927 and 495. The first $\mathcal J$ return uses four $F$ steps, or sixteen shortcut steps. To reproduce this example from the repository root, run

    cd research_directions/sparse-descent-2026-12-12
    python3 -B recurrent.py --seed 927 --index 69 --steps 4

**Count uniformly with the second set.** Allow a short period, a long backward path with controlled multipliers, or a shorter history with sustained growth. In an escaping orbit look at the records of $\log_2 x_t-t/K$ among visits to the six classes. If unbounded above they provide the fast histories. Otherwise late actual maxima have enough time to supply long histories. On a cycle take a maximum among these visits. [Report §§75–76](../research_report/sections/landing_uniform.tex) supplies the exact guards, including the reverse additive correction.

These exponent differences are tiny. Their significance is that the single-word counting exponent can be crossed. The estimates give no practical threshold and cannot eliminate a final exceptional point.

## Reading the estimates in Tao's lecture

The decimals in [Tao's 2020 slides](https://terrytao.wordpress.com/wp-content/uploads/2020/02/collatz.pdf) answer different questions. For $X$ possible starts, draw one arrow from each start to the first point where its orbit passes below a chosen height. Some arrows may be missing, and many can have the same endpoint.

| Question | Quantity | Example |
|---|---|---|
| How many arrows lead to 1? | Lower bound on starts | Slide 38 gives at least $X^{0.84}$ for large $X$. |
| How low does an arrow go? | Height for almost all starts | Slide 53 uses $n^{0.7925}$. Slides 54–55 allow any growing threshold in logarithmic density. |
| How many different endpoints are there? | Upper bound on distinct values | D15 counts common-time images. D16 counts eligible return values. |

For example, a million starts could share a single endpoint. This would increase the first count and leave the last count at one. The fact that $0.7925<0.94996$ tells us nothing about which estimate is stronger.

[Report §77](../research_report/sections/landing_tao.tex) follows the other leads as well, including the finite verification and cycle clocks, the sign of the additive term, the gap between powers, FRACTRAN and the drift heuristic. On slide 47, $3/4$ is a geometric factor. For a geometric division count $G$ with probability $2^{-j}$ at $j\ge1$, the arithmetic mean of $3/2^G$ is one. An analogous distinction holds in the [landing law](../research_directions/landing-dynamics-2026-12-12/LAW.md).

**Proposition D17 (predecessors of a fixed index).** The classical lower bound gives at least $\Omega(X^{0.84})$ indices below $X$ reaching zero. Under [Mazur's 2026 fixed-target result](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf), every fixed index has a set of predecessors of positive lower natural density.

**Why.** Write $n=2^t m$ with $m$ odd. If $3\mid n$, replace $m$ by $4m+1$. The replacement preserves convergence because $T(4m+1)=4T(m)$. Now multiply by a power of two with exponent less than 18 to enter $S$. At most 36 inputs give the same output and the size increases by a bounded factor. This transfers the historical bound. For the second assertion D10 couples $k$ with $27k+20$ before either can reach a fixed target, with an exceptional fraction tending to zero. The external result then applies to each target separately. A fixed positive lower density depending on the target gives no uniform bound as the target moves.

**How the estimate changes with the target.** [Krasikov and Lagarias, Theorem 2.2](https://arxiv.org/pdf/math/0205002) and the feasible solution used in their Theorem 6.1 yield a separate uniform statement. For every $y\in S$ and $H\ge20\cdot2^{17}y$, at least $c(H/y)^{0.84}$ starts in $S$ reach $y$ without any shortcut value exceeding $H$, with an absolute $c>0$. Choose a nonperiodic target from $4y$ and $2(2y-1)/3$. Both are 2 modulo 3 and reach $y$ in two steps, and at most one can lie on a cycle. Apply their bound at height $H/(5\cdot2^{17})$ and use the same replacement and doubling as above. The [height calculation](../research_directions/related-work-notes-2026-12-12/08-liu.md) gives the details and the scope of the external numerical input. The allowed height exceeds $y$ by a large factor, leaving the smaller-source question open.

**Why this matters for Collatz.** Under that fixed-target result, even one index whose orbit avoided zero would force positive lower density of such indices. Proving that a set of upper natural density one reaches zero would then suffice. Reaching a slowly growing bound leaves this step open.

## From a growing height to a sharp time for $F$

Slides 58–62 contain the most useful additional idea. Compare two samples **at their first crossing of a level**. Comparing them after a fixed number of steps would treat early and late crossings differently.

**Theorem D18 (first passage to a slowly growing index).** Suppose $f(k)\to\infty$ and $\log f(k)=o(\log k)$. Write $h_f(k)$ for the first number of jumps until $F^{h_f(k)}(k)\le f(k)$, and $\sigma_f(k)$ for the shortcut time spent. Count any failure as infinite. The limits below hold in logarithmic density. The fraction outside any fixed tolerance tends to zero under weights $1/k$.

$$
 \frac{h_f(k)}{\log_2 k}\longrightarrow 0.634710694\ldots,\qquad
 \frac{\sigma_f(k)}{\log_2 k}\longrightarrow 4.818841679\ldots .
$$

The same conclusions in natural density use the additional [uniform-to-logarithmic comparison of Mazur, Theorem 3.1](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf#page=5). These are mathematical arguments. We checked the cited statements without replaying the external formalizations.

**Example.** For $f(k)=\log\log k$ the number of bits remaining at the threshold is negligible compared to the original bit length. The same leading time applies to $\log k$ or $\sqrt{\log k}$. A threshold of $\sqrt{k}$ is different. It leaves half the original bits, so the fixed-power estimate gives half the leading time, about $0.31736\log_2 k$ jumps.

**Check the constants.** Half the shortcut inputs are odd in the typical prefix. The resulting drop in bits per shortcut step is $\Delta=1-(\log_2 3)/2$. The first clock constant is $1/(\mu\Delta)$ and the second is $1/\Delta$, where $\mu=262143/34528$ is the mean gap from the return law. The assertion is asymptotic and supplies no numerical cutoff. Substituting a fixed target such as zero is invalid.

**What controls the last part of the descent?** The [fixed-power estimate](../research_directions/landing-dynamics-2026-12-12/TYPICAL.md) already predicts the time to reach $x^b$ for $x=27k+20$ and any fixed $0<b<1$. Letting $b$ depend on $k$ without further work would lose control of the error. Instead use D10 to couple $27k+20$ to a nearby odd-source experiment, then apply [Tao's Proposition 1.11](https://arxiv.org/pdf/1909.03562v7#page=8). A buffer between the odd threshold and the landing threshold accounts for a possible run of halvings. The first-passage distributions at neighboring scales differ by $O((\log X)^{-c})$ at level $X$. When the logarithms of the levels decrease geometrically, the errors sum to a bound controlled by the final level. The remaining time costs at most a constant times the logarithm of the first level in that tail. Taking this level sufficiently low proves D18.

[Report §78](../research_report/sections/landing_tao.tex) gives the proof, including conditioning on unions of classes modulo $2^a3^q$ with $a+q=o(\sqrt{\log z})$ on the stated blocks at scale $z$. The adaptive depth grows faster. In the explicit family of S34, however, D12 and the logarithmic wait for $\mathcal J$ show that all but an exponentially small relative fraction in the depth reach zero or a member of $\mathcal J$ below $k^\epsilon$ for any fixed $\epsilon>0$. The exceptional inputs still need a pointwise proof.

## Passage times on thin progressions

Consider the two starts of S34. The congruence on $4k+3$ fixes roughly half of the ternary digits. Even a natural-density-one theorem about unrestricted starts could miss this entire sample. The way forward is to keep the progression as the sample throughout the descent.

**Theorem D19 (polynomial targets on thin progressions).** Take $2^\ell$ consecutive integer parameters $a$, put $x=3^p a+c$ with $p\ge0$ integral, and write $B=\ell+p\log_2 3$. Assume $x\asymp2^B$ and $\ell\ge\eta B$ for a fixed $\eta>0$. Let $\tau$ be the first positive time to 1 or to an element of $S$ at most $B^{10}$. Write $V_\tau$ for the number of visits to $S$ at times 1 through $\tau$. Outside a relative fraction $O(B^{-0.0004})$,

$$
 \tau=B/\Delta+O(\sqrt{B\log B}),\qquad
 V_\tau=B/(\mu\Delta)+O(\sqrt{B\log B}).
$$

**Why use successive records?** If $o_t$ counts odd inputs before time $t$, put $P_t=o_t\log_2 3-t$. An odd step adds $1/2$ to the affine formula. At time $t$ its contribution is $1/2$ times the multiplier of the remaining steps. Thus

$$
 T^t x=2^{P_t}x+\frac12\sum_{0\le i<t,\ T^i x\ {\rm odd}}2^{P_t-P_{i+1}}.
$$

At a new low of $P_t$ every summand before the factor $1/2$ is at most one. The whole correction is at most $t/2$. At such times one can compare the next block of actual parities with formal binary words, keeping the additive errors small enough to count the original parameters. The [proof and error estimates](../research_directions/adjacent-runs-2026-12-12/RECORDS.md) use the rational Subspace Theorem, so the starting scale is ineffective.

**Example from S34.** Write $q=\lceil349d/700\rceil+19$. The two starting progressions have steps $3^{q+3}$ and $3^{q+1}$. Both have about $3^{d-q}$ parameters up to constant factors. Thus $\ell/B\to351/700$ for both, and the theorem applies simultaneously after padding the parameter interval to a power of two. The two estimates alone give no reason for the paths to meet.

The adaptive set has at most $O(M^{19/20})$ members in each interval of length $M$. Once the predicted size falls far enough that this count is small relative to the sample, a second counting argument rules out adaptive visits for a long interval on most trajectories. One strictly decreasing $G$ step then covers at least $351/665-o(1)$ of the predicted total number of ordinary landings, possibly after earlier adaptive steps. The fraction comes from $(351/700)/(19/20)$. The estimate permits exceptional inputs. Arbitrarily slowly growing targets on these thin samples remain open.

## Prescribing both clocks in an inverse tree

**Theorem D20 (exact first arrivals).** Choose any positive arithmetic progression and any positive target $y$ prime to 3. For every sufficiently large fixed odd count, every sufficiently late shortcut time occurs as a first arrival at $y$ from the progression. All earlier states can exceed $y$. In particular take $y=1$. A compatible parity prefix can be included by first intersecting with its binary class.

The order of the choices is important. Write the stride as $2^k3^d q$ with $q$ prime to 6. Let $o$ count the odd inputs forced by the initial $k$ bits, and put $s=1+v_3(\operatorname{ord}_q 2)$, using order one at $q=1$. An odd count of $o+r$ suffices for every $r\ge s+q-1$. For $q>1$ a second sufficient threshold on $r$ is $s+\lceil 4\lceil\log_2 q\rceil\ln q\rceil$.

Think of the $r$ odd positions as movable letters. The final one fixes the ternary congruence. Only $s-1$ preceding positions can affect which exponents are compatible with that last position modulo the order of 2 at $q$. The remaining positions can move independently. Switching any one of them from residue 0 to 1 adds a unit modulo $q$. Each switch adds a translate of the reachable set by a generator, enlarging it until full. [Lean proves the sequence lemma](../lean/Collatz/Subset.lean). To turn residues into letters, give the positions increasing representatives. Extra whole periods fit once the time is large enough.

The [counting proof](../research_directions/shifted-runs-2026-12-12/COUNTS.md) gives a polynomial on each time class for all sufficiently late times. The degree is $r$. For $q=1$ the leading term for $t$ additional steps is

$$
 \frac{t^r}{r!\,2\cdot3^{d+o+r-1}}.
$$

Other factors of the modulus can bias this coefficient. For example at exactly two odd inputs and time $3\bmod6$, the relative leading counts for starts modulo 7 reaching 5 are $1,0,1,1,2,0,1$ in residue order. The bias falls exponentially in $r$ for fixed $q$. [Report §82](../research_report/sections/sequence_patterns.tex) gives the Fourier estimate and strict first-passage check. These are written arguments. S47 is the Lean case with one additional odd step and $q=1$.

One can also prescribe any finite list of compatible residue observations at successively lower selected states, ending at 1. Work backwards and require every intermediate class to admit a value prime to 3. Choose the two step counts on each leg in any prescribed congruence classes. The result says how much freedom one has in **choosing** a starting point. It gives no density-one statement for starts below a fixed size.

## Changes to the extremal cycle word

**Theorem D21 (separation from the mechanical word).** Let a hypothetical positive cycle have least period $N$ and $O$ odd inputs. Compare its parity sequence with any rotation of the successive differences of $\lceil i O/N\rceil$. If $H$ letters differ and one cyclic interval of length $t$ covers the differences, then along any family with $N\to\infty$,

$$
 H/\sqrt N\longrightarrow\infty,\qquad
 t\ge \frac{N}{2-1/\log_2 3}-o(N).
$$

This means the differing positions must span at least about 73 percent of a long period. It does **not** say that 73 percent of the letters differ.

The basic sequence lemma is that distinct starting values in an interval of $2^\ell$ consecutive integers have different length-$\ell$ parity strings. [Lean proves it and the two-sided estimate](../lean/Collatz/TwoSided.lean). A mechanical sequence has at most $\ell+1$ such strings. Editing $B$ letters introduces at most $B\ell$ more. On long arcs with bounded $B$, this low complexity activates [the finite window](../research_directions/shifted-runs-2026-12-12/WINDOW.md). Such an arc from $x$ has length at most $\log_2 x$ up to a sublinear error. If $H=O(\sqrt N)$ then all bit lengths are $O(\sqrt N)$, and averaging produces a longer arc with bounded $B$.

[The full proof](../research_directions/shifted-runs-2026-12-12/MECHANICAL.md) uses the external logarithm estimate specified there and the earlier Subspace Theorem argument. The threshold is ineffective. A separate elementary calculation for $N=217{,}976{,}794{,}617$ and $O=137{,}528{,}045{,}312$ forces at least 740,726 changes spanning at least 125,406,781,127 cyclic positions. [Report §85](../research_report/sections/record_sequences.tex) separates the finite and asymptotic claims.

## Counting distinct odd images

Write $S$ here for the odd-to-odd map. Take the odd integers up
to $X$ coprime to three, apply $S$ exactly $r$ times, count each
output once and divide by $X$. Let $\rho_r$ be the limit as
$X$ grows. How fast does the number of distinct images shrink?

**Theorem D22 (exact odd-image rate).** With $H_2$ denoting binary
entropy in bits, let $p_*=0.6090897679\ldots$ be the solution in
$(1/2,1)$ of $H_2(p_*)=p_*\log_2 3$. Then

$$
 \lim_{r\to\infty}\rho_r^{1/r}
 = 3\,2^{-1/p_*}=0.9613731257\ldots .
$$

The next three steps connect two results in the literature.

1. The least number $F(b)$ of divisions needed for $r$ inverse odd
   steps depends on the terminal class $b\bmod3^r$ if we ignore
   the condition that the ancestor be prime to three. Each word
   admits two of the three next ternary digits with that condition.
   [Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185)
   therefore give $3\rho_r\ge\sum_b 2^{-F(b)}$.
2. Draw $r$ independent geometric division counts of parameter $p_*$.
   The gate class $b$ determined by these counts has law $Q$.
   We have $\mathbb E_Q F\le r/p_*$ by using the drawn word.
   [Leen's Theorem C](https://doi.org/10.5281/zenodo.23268832)
   gives $H(Q)=r\log_2 3-o(r)$.
3. Apply Jensen's inequality to $2^{-F(b)}/Q(b)$ on the support.
   Then $\log_2(3\rho_r)\ge H(Q)-\mathbb E_Q F$. Taking roots
   reaches the earlier upper bound exactly.

The improvement is at the level of the root. A factor polynomial
in $r$ disappears on taking roots. We also obtain uniform vanishing
relative error for $r\le(p_*-\epsilon)\log_2 X$ for each fixed
$0<\epsilon<p_*$. The previous coefficient was $0.5734159393\ldots$.
[The full calculation](../research_directions/inverse-competition-2026-12-13/ODD_RATE.md) explains the
consequence for the proposed overlap estimate.

## Why the least record source usually descends

For $K_k$ from S51, take density in the source first, then let
record depth $k$ grow. This changes the question. Odd count $h$
can vary because the shortcut time $t$ now satisfies $2h-t=k$.

**Theorem D23 (two record rates).** Write $d_k=d(K_k)$.
For every fixed $c>0$ the following roots exist.

| Population | Exponential rate |
|---|---:|
| All least sources of positive outputs | $0.8958590683\ldots$ |
| The same sources with $P^k(n)\ge cn$ | $0.8759303612\ldots$ |

In fact $d_{k+l}\ge d_kd_l$. Among the first population, the time
per record concentrates at $4.5833812787\ldots$ and the output ratio
raised to $1/k$ at the first rate. The fraction outside any fixed
tolerance is exponentially small.

Here is why the two rates differ. At odd proportion $p=h/t$ there
are about $2^{tH_2(p)}$ words on the exponential scale and at most
$3^h$ distinct output classes. The [fixed-count theorem](../research_directions/inverse-competition-2026-12-13/ENTROPY.md)
shows that the smaller exponent really is attained. The first-hit
restriction costs no exponential factor. Concatenate long blocks
of positive balance and append a run of ones longer than one block.
This guarantees a final record despite any overshoot within a block.
The [residue product in Lean](../lean/Collatz/ResidueProduct.lean)
explains how to distinguish the concatenations.

Each output class reached this way contributes $2^{-t}$ in source
density at this length. The base-two exponent per record is

$$
 \frac{\min(H_2(p),p\log_2 3)-1}{2p-1}.
$$

It peaks at $p_*$. But at this proportion the multiplier $3^h/2^t$
shrinks exponentially. A fixed positive minimum ratio requires
asymptotically $p\ge\log_3 2$, moving the maximum to that boundary.
See [the proof and sharper estimates](../research_directions/inverse-competition-2026-12-13/RATE.md).

A least failure would have to satisfy the second test with $c=4/9$
at **all** depths. Even an exact count at every depth need not rule
out a single such integer. The entropy and limit arguments in
D22–D23 are written proofs.

### Counting the same output only once

Return to 39 and 52 from §4.34. The example extends to all $j\ge0$.

$$
 P^3(39+96j)=P^3(52+128j)=99+243j.
$$

The two rows have the following slopes in the index coordinate.

| Shortcut word | Odd inputs | Time | Slope |
|---|---:|---:|---:|
| $01111$ | 4 | 5 | $81/32$ |
| $1100111$ | 5 | 7 | $243/128$ |

Both words give balance three. Spending an extra odd step also
requires an extra even step, multiplying the slope by $3/4$.
Every target in the displayed progression comes from the first
row at a lower cost in starting height. In fact that source is
the least possible by the [growth-word theorem](../research_directions/inverse-competition-2026-12-13/LEAST_GROWTH.md).
With sources at most $X$ the progression contributes $X/96+O(1)$
distinct outputs. Adding another $X/128$ would count the second
row's outputs twice.

This is why the counting proof groups paths by terminal residue
before taking an average. At a finite cutoff, split overlapping
progressions into classes of one common ternary modulus. On each
class use the largest available slope. The intercept affects only
a bounded number of endpoints for that cutoff. A separate bound
on the slowly growing or contracting paths justifies removing
the cutoff.

What happens to 39? It stays least through depth 12, reaching
513, then reaches zero at depth 13. The following example was
checked by kernel reduction in the [Lean project](../lean/README.md).

```lean
import Collatz.Competition
open Collatz Collatz.Record

example : K 12 39 := by decide +kernel
example : orbit step 12 39 = 513 := by decide +kernel
example : orbit step 13 39 = 0 := by decide +kernel
```

The first collision settles the induction step for 52. It takes
a separate computation to settle 39. The missing argument has
to work for every starting integer.

## Do optimal prefixes become rarer?

**Theorem D24 (both minima).** Start with the least sources $K_k$
of D23. Keep only those whose every shortcut prefix through the
first record of height $k$ minimizes both time and starting value
among section arrivals at equal balance. Competitors can have
overshot that balance. For the resulting $L_k$ we have

$$
 \lim_{k\to\infty}d(L_k)^{1/k}=0.8958590683\ldots,\qquad
 |L_k\cap[1,X]|=Xd(L_k)+O(3^{(k+\log_2 X)/2}).
$$

So the extra requirements can remove individual sources while
leaving the exponential rate unchanged. To see why, take any
class of endpoints at a fixed length. Choose the winning path
allowing earlier overshoots. Truncate at its own first record.
By prefix closure the truncated path still wins. On sufficiently
large lifts the multiplier gap also excludes every longer rival
from a smaller start. Summing the cost of the truncations gives
the geometric factor $1+3/4+(3/4)^2+\cdots=4$ in the proof.

Add the floor that the path from $4n-1$ never falls below $4n-1$
through the record. Now the density is of order $\eta^k k^{-3/2}$
for $\eta=0.8759303612\ldots$. The matching lower bound here uses
[manuscript 178/v1, Theorem 1](https://rstation.ai/problems/collatz/papers/178/v1).
The [uniform counting proof](../research_directions/optimal-prefixes-2026-12-13/UNIFORM.md)
separates that dependency from the upper bound. These estimates
leave the universal condition of S55 open.

**Proposition D25 (first entries at a fixed charge).** Consider
one nonrepeating shortcut trajectory $x_j$. For any positive
start $z$ that eventually meets it, define its charge by

$$
 \Xi(z)=z\exp\left(\sum_{i\ge0}c(T^i z)\right),\qquad
 c(u)=\begin{cases}\log(1+1/(3u))&u\text{ odd},\\0&u\text{ even}.\end{cases}
$$

A first entry at date $k$ means the first meeting with the set
of trajectory values occurs at $x_k$. For a fixed charge $Y$
and an interval of dates $I$, let $\Delta_I$ be the variation of
the tails $\sum_{j\ge k}c(x_j)$ over $k\in I$. The number of
distinct entry dates in $I$ at this charge is

$$
 O\big((\sqrt{Y}+Y\Delta_I)^p\log(2Y)\big),\qquad
 p=H_2(\log_3 2)-10^{-10}.
$$

The point of fixing the charge is that an arrival using $d$ extra
odd inputs at equal balance must have $Y=(4/3)^d\Xi(x_0)$.
Choose one incoming path per date. Their portions before entry
are disjoint. After removing paths with large corrections, the
remaining starting values lie in one short interval. Apply the
uniform image bound to their union. If the specified trajectory
stays above its start and $d$ is fixed, the count on the whole
trajectory is $O_d(x_0^{p^2}\log(2x_0))$. The constants are
ineffective. See [the localization proof](../research_directions/optimal-prefixes-2026-12-13/ENTRIES.md)
and [the dependence on orbit growth](../research_directions/optimal-prefixes-2026-12-13/DIMENSION.md).
A small upper bound on possible dates does not produce a rival.

## How long does a typical orbit avoid marks?

**Proposition D26 (consequence of Inselmann).** For each fixed
$0<\epsilon<1$, almost every $n$ in natural density reaches
$[1,n^\epsilon]$ within $O(\log n)$ shortcut steps with no
marked input before that visit. The marks are those of S59.

Indeed fix the simultaneous approximation of §6.7 with tolerance
$\delta=\epsilon/100$. At an input $x_i>n^\epsilon$ take a block
of $r=\lfloor(\epsilon/2)\log_2 n\rfloor$ steps. This fits both
the mark test and the remaining approximation window. A mark
requires more than $3r/5$ odd inputs. Compared with the geometric
factor $(\sqrt3/2)^r$, this gives an excess factor greater than
$3^{r/10}$. The simultaneous approximation allows at most
$n^{2\delta}$, a contradiction for large $n$.

See [the details](../research_directions/optimal-prefixes-2026-12-13/HYDRA.md). The first small value is
selected by the dynamics. Applying the almost-all theorem again
at that value would need a new distribution argument. This leaves
room for exceptional behavior later on the trajectory.

A further limit on narrowing the search by congruences comes from
[the simultaneous progression argument](../research_directions/optimal-prefixes-2026-12-13/PROGRESSIONS.md).
For fixed $M$, if the time to 1 exceeds $v_2(n)$ plus a constant
depending only on $M$, every residue class modulo $M$ contains
a representative with that same stopping time and size at most
$C(M)n$. Thus even a PR time bound on one entire progression
would transfer to all inputs. The order of visits in S61 and
S62 carries information that a fixed residue class misses.
