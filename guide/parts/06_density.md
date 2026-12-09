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

The following implication was isolated in the strategy assessment. It gives a precise theorem to seek without assuming independence beyond time $b$.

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

An earlier cut offers an exact framework for attacking (6.11). At $t_0=b-\ell\ge h$, each parity cylinder has inputs $n=a_w+2^{t_0}r$ and images

$$
T^{t_0}(n)=c_w+3^{o_w}r,
$$

over an interval of $2^\ell$ parameters. No previous descent imposes linear inequalities in $r$, leaving an exact, possibly empty, interval. Retain each interval, its original source expression, and its prefix odd-count weight. The new task is an averaged discrepancy or moment bound over this family of affine progressions. A single interval supplies only $\ell$ additional free bits, ending again at time $b$. Cutting earlier alone does not extend the independent-bit window.

## 6.9. Densities of certificate families and the interpretation of experiments

**Theorem D9 — a sufficient condition for summing infinitely many cylinder densities.** Suppose disjoint canonical parity cylinders $C_g$ have depths $K_g$, and each accepted family $U_g$ satisfies $C_g\cap[L_g,\infty)\subseteq U_g\subseteq C_g$. Suppose all but finitely many $C_g$ lie in a finite residue cover $V_k$, with $d(V_k)\to0$. Then

$$
d\left(\bigcup_gU_g\right)=\sum_g2^{-K_g}.
$$

**Proof.** Finite subunions have their exact density sums. Omitted cylinders have upper density at most $d(V_k)$. The cutoff exceptions in the retained finite subunion are finite; all other exceptions lie in $V_k$. Let $k\to\infty$. $\square$

The final hypothesis is essential: an infinite union of finite exception sets can be large. The repository supplies explicit covers, for example words avoiding $00$ have cylinder mass at most $(3/4)^{\lfloor k/2\rfloor}$. This supports exact densities of named terminal-ladder, multi-burst and connector subsets, with rational numerical enclosures. They measure additional first-descent coverage of specified selectors, not the density of divergent orbits; nested families must not be added twice. See [density.tex](../research_report/sections/density.tex).

There are also proved limitations. The complete one-odd-run inverse template covers a set of odd targets congruent to one modulo three with absolute natural density at most $79/1404$. Its complement in that ambient residue class has density at least $155/1404$. For Mersenne exponents the report separately controls the number of active rules and proves a positive lower density of missed exponents. A bare sum of cylinder weights would not justify that second infinite-union statement. See [inverse_density.tex](../research_report/sections/inverse_density.tex).

Finite trajectory tables, numerical Fourier averages, scatter plots, and branch-frequency summaries are useful controls and conjecture generators. Their evidential content is their stated sample and stopping rule. Exact rational density enclosures become theorems only through a proved remainder estimate; a floating average is illustrative. Likewise, many scattered occurrences of a favorable phase pattern do not imply the estimate for one long initial block: order affects both offsets and accumulated size. Chapter 5 treats the project's explicit scattered-switch countermodels. The forward research criterion is a relative bound such as (6.11), or a source-arithmetic exclusion strong enough to remove a specified surviving word.
