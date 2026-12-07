# Uniform tilted damping and fixed-sum Syracuse Fourier decay

Status: complete argument, independently reviewed by the proof-strategy agent; no remaining mathematical gap identified in that review. This is an extension of the probabilistic part of Tao's Section 7, not a transfer theorem for any specified Collatz trajectory. The only imported geometric ingredient is Tao's deterministic black-triangle lemma (v7, Lemma 7.4). No conditional total-variation mixing is asserted.

Primary source: Terence Tao, *Almost all orbits of the Collatz map attain almost bounded values*, arXiv:1909.03562v7, https://arxiv.org/html/1909.03562v7 (16 July 2026), Section 7. In particular, Proposition 7.3 is the nonnegative damping estimate being extended. The argument below replaces the two-dimensional local-limit step by an exact negative-binomial renewal potential and replaces the corrected Lemma 7.9 by a stopped-crossing estimate with its survival indicator retained.

## 1. Statement

Write
\[
\kappa=\log_2 3,
\qquad K=[\mu_-,\mu_+]\Subset(\kappa,\infty).
\]
For a positive composition \(a=(a_1,\ldots,a_n)\), let
\[
F_n(a)=\sum_{j=1}^n3^{n-j}2^{-(a_j+\cdots+a_n)}
\quad\text{in }\mathbb Z[1/2].
\]
For \(3\nmid\xi\), its value modulo \(3^n\) is interpreted using the inverse of 2.

**Theorem (uniform fixed-sum primitive Fourier decay).** For every \(A>0\) there is \(C_{A,K}\) such that, for every \(n\ge1\), every integer \(s\) with \(s/n\in K\), and every \(\xi\bmod3^n\) not divisible by 3,
\[
\left|
\binom{s-1}{n-1}^{-1}
\sum_{\substack{a_i\ge1\\\sum_i a_i=s}}
\exp\!\left(\frac{2\pi i\xi[F_n(a)]_{3^n}}{3^n}\right)
\right|\le C_{A,K}n^{-A}.
\tag{1}
\]

The theorem concerns only primitive Fourier coefficients. In particular it does not imply an unrestricted analogue of Tao's fine-scale total-variation theorem for fixed sums. It also gives no distributional statement about the actual valuation sequence of a specified integer.

The argument proves a little more: for independent \(a_i\sim\operatorname{Geom}(\mu)\), uniformly in \(\mu\in K\), arbitrary conditioning events measurable with respect to the pair totals in the reversed word, together with its unpaired final letter when \(n\) is odd, preserve rapid Fourier decay whenever their probability is bounded below by a fixed negative power of \(n\).

## 2. Pairing is unchanged under tilting

Use the reversed normalization
\[
G_n(a)=\sum_{j=1}^n3^{j-1}2^{-S_j},
\qquad S_j=a_1+\cdots+a_j.
\]
Reversing a composition exchanges \(F_n\) and \(G_n\), and preserves the uniform fixed-sum law.

Set \(q_\mu=1-1/\mu\). The geometric mass function is
\[
\Pr_\mu(a_i=k)=\mu^{-1}q_\mu^{k-1},\qquad k\ge1.
\]
If \(B_j=a_{2j-1}+a_{2j}\), then
\[
\Pr_\mu(B_j=b)=(b-1)\mu^{-2}q_\mu^{b-2},\quad b\ge2,
\qquad d_\mu:=\mathbb E_\mu B_j=2\mu.
\tag{2}
\]
Conditionally on \(B_j=b\), the split is uniform on the \(b-1\) positive pairs, independently of \(\mu\). The conditional characteristic-function factor for a pair is therefore
\[
f(x,b)=\frac1{b-1}\sum_{h=1}^{b-1}\chi((2^h+3)x),
\]
where \(\chi(z)=\exp(2\pi i\xi [z]_{3^n}/3^n)\) and \([z]_{3^n}\) denotes reduction in \(\mathbb Z/3^n\mathbb Z\) under the ring map from \(\mathbb Z[1/2]\). In particular,
\[
f(x,3)=\tfrac12\chi(5x)+\tfrac12\chi(7x).
\tag{3}
\]
The mark probability is
\[
p_\mu:=\Pr_\mu(B_j=3)=\frac{2(\mu-1)}{\mu^3}>0.
\tag{4}
\]
On a compact interval \(K\), this probability has a positive lower bound.

For \(N=\lfloor n/2\rfloor\), define
\[
\theta(j,l)=\left\{\frac{\xi3^{2j-2}[2^{1-l}]_{3^n}}{3^n}\right\}_{(-1/2,1/2]},
\]
and call a lattice point \((j,l)\), \(1\le j\le N\), black if \(|\theta(j,l)|\le\varepsilon\), white otherwise. Let \(W\) be the white set. Equation (3) implies, for sufficiently small \(\varepsilon\),
\[
|f(3^{2j-2}2^{-l},3)|\le e^{-\varepsilon^3}
\qquad ((j,l)\in W).
\]
Conditioning on all the pair totals (and the unpaired last letter if needed) therefore gives
\[
|\mathbb E_\mu\chi(G_n)|
\le\mathbb E_\mu D_{n,\xi},
\qquad
D_{n,\xi}:=
\exp\!\left[-\varepsilon^3
\sum_{j=1}^N1_{\{B_j=3\}}1_W(j,B_1+\cdots+B_j)
\right].
\tag{5}
\]
The same pointwise conditional estimate remains true with any event measurable in those conditioning variables inserted.

We will prove, for every \(A>0\),
\[
\sup_{\mu\in K}\mathbb E_\mu D_{n,\xi}
\ll_{A,K}n^{-A},
\tag{6}
\]
uniformly in the primitive frequency \(\xi\).

## 3. The deterministic ingredient and its use

Tao's Lemma 7.4 applies unchanged: the black set is a disjoint union of lattice triangles
\[
\Delta=\{(j,l): j\ge j_\Delta, l\le l_\Delta,
\alpha(j-j_\Delta)+(l_\Delta-l)\le h_\Delta\},
\qquad \alpha=\log_2 9,
\tag{7}
\]
where \(j_\Delta,l_\Delta\) are integers. Distinct triangles are separated by a distance tending to infinity as \(\varepsilon\downarrow0\); all are separated from the right boundary of the strip by a distance tending to infinity as well. Rescaling Tao's triangle size by \(\log2\) gives (7). Integer rounding changes the right-tip bound only by \(O(1)\).

The crucial strict inequality for our extension is
\[
d_\mu=2\mu>\alpha
\tag{8}
\]
uniformly on \(K\). Write
\[
\eta=1-\alpha/d_{\min}>0,
\qquad d_{\min}=2\mu_-.
\]
All constants below may depend on \(K\), and \(\varepsilon\) is chosen sufficiently small in terms of \(K\). It need not depend on \(n,\xi\), or on the desired decay exponent \(A\).

## 4. An exact renewal potential

Let \(J\) be the first index with \(B_J=3\), and define the marked holding increment
\[
V=(J,L),\qquad L=B_1+\cdots+B_J.
\]
Successive marked locations form a renewal process with independent increments distributed as \(V\).

The generating function is
\[
\mathbb E_\mu e^{uJ+vL}
=
\frac{p_\mu e^{u+3v}}
{1-\mathbb E_\mu[e^{u+vB};B\ne3]}.
\tag{9}
\]
Because \(p_\mu\) is bounded below on \(K\), while \(B\) has a uniform exponential moment, (9) is finite and uniformly bounded on a fixed real neighborhood of \((0,0)\). Thus \(V\) has a uniform exponential tail. Moreover,
\[
\mathbb E_\mu V=(p_\mu^{-1},d_\mu p_\mu^{-1}),
\qquad L\ge2J+1\ge3.
\tag{10}
\]

Let
\[
U_\mu(j,l)=\sum_{k\ge0}
\Pr_\mu(V_1+\cdots+V_k=(j,l)).
\]
There is an exact one-dimensional expression:
\[
\boxed{
U_\mu(j,l)
=p_\mu\Pr_\mu(B_1+\cdots+B_{j-1}=l-3)
\quad(j\ge1),
}
\tag{11}
\]
with \(U_\mu(0,0)=1\), and \(U_\mu(j,l)=0\) whenever either coordinate is negative or \(j=0,l\ne0\). Indeed, because horizontal increments are positive, a renewal point at horizontal coordinate \(j\) occurs exactly when the \(j\)-th pair is marked; its vertical coordinate is the accumulated pair sum.

This identity avoids an appeal to a two-dimensional local limit theorem. In particular no untracked covariance or aperiodicity constant enters the extension.

### Uniform local estimate

For independent geometric variables with \(\mu\in K\), Stirling's bounds applied to
\[
\Pr_\mu(a_1+\cdots+a_k=t)
=\binom{t-1}{k-1}\mu^{-k}q_\mu^{t-k}
\]
give a Gaussian local bound in the central region; exponential Chernoff bounds give the tails. All constants are uniform on \(K\). Explicitly, with
\[
\mathcal G_h(x)=e^{-c x^2/(1+h)}+e^{-c|x|},
\]
for a sufficiently small \(c=c_K>0\), (11) yields
\[
U_\mu(j,l)
\le\frac{C_K}{\sqrt{1+l}}
\mathcal G_l\!\left(j-\frac{l}{d_\mu}\right).
\tag{12}
\]
Here the isolated cases \(j=0,1\) are included by enlarging the constant. To check uniformity directly, the large-deviation rate for a geometric sum at \(t=kx\) is
\[
I_\mu(x)=\log\mu-(x-1)\log q_\mu-x\log x+(x-1)\log(x-1).
\]
It satisfies \(I_\mu(\mu)=I'_\mu(\mu)=0\), \(I''_\mu(x)=1/[x(x-1)]\), a uniform quadratic lower bound around \(K\), and a uniform linear lower bound sufficiently far from \(K\). The factor \((1+l)^{-1/2}\) in (12) follows by comparing \(j\) and \(l/d_\mu\) in the central region; away from that region any change of polynomial prefactor is absorbed in the exponential bound.

### Vertical first passage

Let \(\tau_h=\min\{k\ge1:L_1+\cdots+L_k>h\}\). Then
\[
\Pr_\mu\left(V_1+\cdots+V_{\tau_h}=(j,l)\right)
\le
\frac{C_K e^{-c_K(l-h)}}{\sqrt{1+h}}
\mathcal G_h\!\left(j-\frac{h}{d_\mu}\right),
\quad l>h.
\tag{13}
\]
For completeness, decompose according to the preceding renewal point \((a,b)\), where \(b\le h\). The probability in question is exactly
\[
\sum_{a\ge0,\,0\le b\le h}U_\mu(a,b)
\Pr_\mu(V=(j-a,l-b)).
\]
Using the exponential tail from (9), put \(u=j-a\ge1\), \(v=h-b\ge0\), and bound this by
\[
C e^{-c(l-h)}
\sum_{u\ge1,\,0\le v\le h}e^{-c(u+v)}U_\mu(j-u,h-v).
\]
Insertion of (12) gives (13): for \(v\le h/2\), convolution of a Gaussian-plus-exponential bound with an exponential kernel preserves that form after decreasing \(c\); for \(v>h/2\) the factor \(e^{-cv}\) absorbs all polynomial losses. The same elementary split in \(u+v\) handles shifts larger than \(h\). This also proves the bound for \(h=0\), directly from (9).

## 5. Exiting a black triangle produces a white point with positive probability

Let \(x=(j,l)\in\Delta\), and let \(h=l_\Delta-l\). Stop at vertical first passage above \(l_\Delta\). By (13), with probability at least a fixed \(\rho_0>0\),
\[
Y_J=j+h/d_\mu+O_K(\sqrt{1+h}),
\qquad
l_\Delta<Y_L\le l_\Delta+O_K(1).
\tag{14}
\]
The endpoint is within distance \(O_K(1)\) of \(\Delta\). Indeed the possible horizontal excess beyond the top edge is bounded by
\[
-(1/\alpha-1/d_\mu)h+O_K(\sqrt{1+h}),
\]
whose positive part is bounded uniformly in \(h,\mu\). The left edge creates no difficulty because horizontal increments are positive. Lattice rounding costs only \(O(1)\).

Choose \(\varepsilon\) so small that the triangle separation and the right-boundary clearance exceed twice the resulting distance bound. Then the endpoint in (14) is in the strip and in no black triangle. Hence
\[
\boxed{\Pr_\mu(Y\in W)\ge\rho_K>0.}
\tag{15}
\]
This holds uniformly for every starting point in every black triangle, including small triangles.

### A stopped-crossing estimate

Start a renewal walk from any point in the strip. Enter a first black triangle if possible, cross its top, then enter the next black triangle if possible, and repeat. Let \(r\) be the number of such triangle entries. At each of the first \(r-1\) completed crossings let \(Z_i\) indicate that the exit point is white. The strong Markov property and (15) give, with \(q=1-\rho_K(1-e^{-1})<1\),
\[
\boxed{
\mathbb E_\mu\left[1_{\{r\ge R\}}
 e^{-\sum_{i=1}^{R-1}Z_i}\right]\le q^{R-1}.
}
\tag{16}
\]
Proof: induct on \(R\). On entering a triangle, condition at its top-crossing time; the future survival-weighted expression is bounded by the inductive supremum. The conditional expectation of \(e^{-Z_i}\) is at most \(q\). If no next entry occurs, the survival indicator is zero. This is exactly why that indicator must be retained. The top heights of successive triangles increase strictly, so counted exit points are distinct.

Consequently, for every integer \(M\ge0\),
\[
\Pr_\mu\left(r\ge R,
\text{at most }M\text{ white points by the }R\text{-th entry}\right)
\le e^M q^{R-1}.
\tag{17}
\]

## 6. After a long crossing, large new triangles are unlikely

Let \(m=N-j\), and suppose \(x=(j,l)\in\Delta\) has
\[
\frac{m}{\log^2m}<h=l_\Delta-l\le\alpha(m+1).
\]
Let \(Y\) be its top-crossing endpoint and \(Y_p=Y+V_1+\cdots+V_p\) thereafter. For a sufficiently large auxiliary constant \(Q\), for
\[
0\le p\le m^{1/10},\qquad 1\le z\le m^{2/5},
\]
one has
\[
\Pr_\mu(Y_p\text{ lies in a black triangle of height at least }z)
\le C_K\frac{Q^2(1+p)}z+C_K e^{-c_KQ^2(1+p)}.
\tag{18}
\]
The estimate is trivial when \(z\le C_KQ^2(1+p)\), so assume the reverse inequality. Put \(w=Q^2(1+p)\).

By (13), the exponential moments of \(V\), and \(p\le m^{1/10}\), outside an event of probability
\[
O_K(e^{-c_Kw})+O_K(e^{-c_Kh^{1/5}})
\]
we have
\[
(Y_p)_L=l_\Delta+O_K(w),
\qquad
(Y_p)_J=j+h/d_\mu+O_K(h^{3/5}).
\tag{19}
\]
The second error probability is absorbed by \(C_Kw/z\) for sufficiently large \(m\).

Suppose \(Y_p=(x,y)\in\Delta'\). Write \(\ell=l_\Delta\) and \(t'=l_{\Delta'}-h_{\Delta'}\) for the new triangle's bottom tip. If \(t'\le\ell-2\alpha\), the explicit lattice projection
\[
x_*:=\min\!\left(x,\left\lfloor j_{\Delta'}+\frac{\ell-t'}\alpha\right\rfloor\right)
\]
satisfies \((x_*,\ell)\in\Delta'\) and
\[
0\le x-x_*\le (y-\ell)/\alpha+1=O_K(w).
\]
Indeed the slice at height \(\ell\) has length at least 2, and its top edge is above \(y>\ell\). At the old top edge, the bounds
\[
x_*\ge j+h/d_\mu-O_K(h^{3/5}+w)\ge j_\Delta,
\]
\[
x_*\le j+h/d_\mu+O_K(h^{3/5})
\le j_\Delta+h_\Delta/\alpha
 -(1/\alpha-1/d_\mu)h+O_K(h^{3/5})
\le j_\Delta+h_\Delta/\alpha
\]
hold for all sufficiently large \(m\), because \(h\gg m/\log^2m\), \(w=O_K(Q^2m^{1/10})\), and the drift gap is uniform. Hence \((x_*,\ell)\in\Delta\) as well. This contradicts disjointness, since \(Y_p\) is above the old top and thus \(\Delta'\ne\Delta\). Therefore \(t'>\ell-2\alpha\). Also \(t'\le y=\ell+O_K(w)\), so \(t'=\ell+O_K(w)\), and (7) forces
\[
(Y_p)_J=j_{\Delta'}+O_K(w).
\tag{20}
\]

Among triangles of height at least \(z\) whose bottom tips are at height \(l_\Delta+O_K(w)\), their left coordinates \(j_{\Delta'}\) are \(\gg_K z\)-separated. To see this, intersect them with the horizontal line \(l=l_\Delta+\lfloor z/2\rfloor\). Each intersection has length \(\gg_K z\), and two such intervals cannot contain a common integer. The assumption \(z\gg_Kw\) ensures that this line lies below every relevant top edge.

The horizontal marginal in (13) assigns total mass \(O_K((w+1)/z)\) to the \(O_K(w)\)-neighborhood of any \(\gg_K z\)-separated set, provided \(z\le\sqrt{1+h}\). This follows by summing the Gaussian bound over disjoint intervals of length comparable to \(z\). Adding an independent horizontal displacement preserves that bound: condition on the displacement and translate the separated set. Here \(z\le m^{2/5}\ll\sqrt h\), so (20) has probability \(O_K(w/z)\). This proves (18).

### A finite block after the long crossing

For every \(M\ge1\) and \(\delta>0\), there is a finite \(P=P(K,M,\delta)\) such that, for all sufficiently large \(m\),
\[
\Pr_\mu\left(
Y_0,\ldots,Y_{P-1}\text{ remain in the strip and contain at most }M
\text{ white points}\right)\le\delta.
\tag{21}
\]
To prove this, choose \(Q\) large enough that the sum of the exponential errors in (18) is at most \(\delta/4\), and then choose \(K_0\) so large that
\[
\sum_{p\ge0}\frac{C_KQ^2}{K_0(1+p)^2}\le\delta/4.
\]
Put \(z_p=K_0(1+p)^3\). For all large \(m\), (18) and the union bound imply that with probability at least \(1-\delta/2\), every black triangle encountered at a time \(p\le m^{1/10}\) has height below \(z_p\). Here \(z_p\le m^{2/5}\) once \(m\) is large enough.

Choose \(R\) so that \(e^M q^{R-1}\le\delta/2\). If at most \(M\) points are white and the path stays in the strip, a first black point occurs within \(M+1\) steps. An entry at time \(p\) into a triangle of height below \(z_p\) must be followed by a top crossing within \(\lceil z_p/3\rceil+1\) more holding increments, since each vertical increment is at least 3. The next black entry then occurs after at most \(M+1\) further steps. Iterating this deterministic bound \(R\) times gives a finite upper bound \(P\) for the \(R\)-th entry. Increase \(m\) so that \(P\le m^{1/10}\). The exceptional probability is then at most \(\delta/2+e^Mq^{R-1}\), proving (21).

The condition that the block stays in the strip is deliberate. Outside the strip a point is neither black nor white, so it cannot be silently counted as white.

## 7. Polynomial damping of arbitrary order

Put \(\lambda=\varepsilon^3\), and for \(j\ge1\) define
\[
Q(j,l)=\mathbb E_\mu
\exp\!\left[-\lambda\sum_{k\ge0}
1_W((j,l)+V_1+\cdots+V_k)\right].
\]
Then
\[
Q(j,l)=e^{-\lambda1_W(j,l)}\mathbb E_\mu Q((j,l)+V).
\tag{22}
\]
For a fixed desired exponent \(A\), define
\[
Q_m=\sup_{j\ge\max(1,N-m),\ l\in\mathbb Z}
\max(N-j,1)^A Q(j,l).
\]
Trivially \(Q_m\le\max(m,1)^A\). We show \(Q_m\le Q_{m-1}\) whenever \(m\) exceeds a constant depending only on \(A,K,\lambda\).

Small values of \(n\) are absorbed into the final constant. It suffices to consider \(j=N-m\ge1\).

**White start.** From (22), the uniform exponential moment of \(J\), and \(J\ge1\),
\[
Q(j,l)\le Q_{m-1}e^{-\lambda}
\mathbb E_\mu\max(m-J,1)^{-A}
\le m^{-A}Q_{m-1}
\]
for large \(m\), because the expectation divided by \(m^{-A}\) tends to 1 uniformly. For example split at \(J=m/2\), Taylor-expand on the first part and use the exponential tail on the second.

**Shallow black start, \(h\le m/\log^2m\).** Cross the top and call the endpoint \(Y\). Apply (22) once more at \(Y\), with a fresh increment \(V'\). Dropping all damping before the top crossing gives
\[
Q(j,l)\le Q_{m-1}\mathbb E_\mu
\left[e^{-\lambda1_W(Y)}\max(m-J_{\tau_h}-J',1)^{-A}\right].
\tag{23}
\]
Here \(J_{\tau_h}\) denotes the total horizontal displacement to that crossing. Using (13) and the exponential moment of \(J'\),
\[
\mathbb E_\mu\left[m^A\max(m-J_{\tau_h}-J',1)^{-A}\right]
=1+O_{A,K}(1/\log m).
\]
The normalized weight is always at least 1. Thus (15) shows that the expectation in (23), after multiplication by \(m^A\), is at most
\[
1+O_{A,K}(1/\log m)-\rho_K(1-e^{-\lambda})<1
\]
for large \(m\).

**Deep black start, \(h>m/\log^2m\).** Choose fixed numbers
\[
\alpha/d_{\min}<q_0<q_1<1.
\tag{24}
\]
By (13), \(h\le\alpha(m+1)\), and the exponential moment of a fixed number \(P\) of further holding increments,
\[
\Pr_\mu(J_{\tau_h+P}>q_1m)\ll_{K,P}e^{-c_Km}.
\tag{25}
\]
Let \(K_A=(1-q_1)^{-A}\). Choose \(M\) so that \(e^{-\lambda M}\le1/(8K_A)\), and \(\delta\le1/(8K_A)\). Choose \(P\) from (21).

Stop after the top crossing and the subsequent \(P\) increments. On the event in (25)'s complement, the entire subsequent block lies in the strip, the normalized polynomial weight is at most \(K_A\), and (21) gives
\[
\mathbb E_\mu\left[
 e^{-\lambda\sum_{p=0}^{P-1}1_W(Y_p)}
 1_{\{J_{\tau_h+P}\le q_1m\}}
\right]
\le\delta+e^{-\lambda M}\le\frac1{4K_A}.
\]
The exceptional event in (25) contributes at most \(m^Ae^{-c_Km}\) after normalization. Inserting the definition of \(Q_{m-1}\) at the stopped point therefore gives
\[
Q(j,l)\le m^{-A}Q_{m-1}
\left(\frac14+O_{A,K,P}(m^Ae^{-c_Km})\right)
\le m^{-A}Q_{m-1}
\]
for large \(m\).

This closes the induction in all three cases. Hence
\[
Q(j,l)\ll_{A,K}\max(N-j,1)^{-A}.
\]
The first marked location is distributed as \(V\); its horizontal coordinate has a uniform exponential tail. Splitting at \(J=N/2\) now proves
\[
\mathbb E_\mu D_{n,\xi}=\mathbb E_\mu Q(V)
\ll_{A,K}n^{-A},
\]
which is (6).

## 8. Conditioning on the total

For \(\mu=s/n\in K\), the probability of \(S_n=s\) is
\[
\Pr_\mu(S_n=s)
=\binom{s-1}{n-1}\mu^{-n}q_\mu^{s-n}
\asymp_K n^{-1/2}.
\tag{26}
\]
The lower bound follows directly from Stirling's formula at the mean, uniformly on \(K\).

All positive compositions with total \(s\) have the same probability. Pairwise conditioning in Section 2 therefore gives
\[
\left|\mathbb E_\mu[\chi(G_n)\mid S_n=s]\right|
\le\mathbb E_\mu[D_{n,\xi}\mid S_n=s]
\le\frac{\mathbb E_\mu D_{n,\xi}}{\Pr_\mu(S_n=s)}.
\]
Apply (6) with exponent \(A+1\) and then (26). This proves (1), after reversing the word. More generally the same argument applies to any event measurable in the pair totals and unpaired last letter, with a polynomial lower bound on its probability.

## 9. Scope and audit notes

- The interval \([32/17,2]\) is contained in the stated range. There the original proof's cutoff \(0.8\) is invalid: \(\alpha/(2\cdot32/17)\approx0.8420\). The choice \(q_0=0.9,q_1=0.95\) in (24) is valid.
- General compact intervals above \(\log_2 3\) require (24), with constants deteriorating as the lower endpoint approaches the threshold.
- The proof does not rely on the two-dimensional covariance being uniformly nondegenerate: equation (11) supplies the needed one-dimensional potential exactly.
- Equation (16) explicitly retains survival to the \(R\)-th triangle. Its omission would be false when the process leaves the strip without finding another triangle.
- Equation (21) explicitly requires staying inside the strip. Equation (25) pays for the complementary event in the final induction.
- Error budgets are chosen through the independent parameters \(M,\delta,Q,K_0,R,P\), in that order where indicated, and then \(m\) is taken sufficiently large. No comparison of incompatible fixed exponential bases is needed.
- Primitive Fourier decay permits strongly nonuniform low-frequency behavior and, by itself, does not prove full conditional fine-scale mixing.
- Nothing above identifies the actual word of \(H_r\) with a sample of this composition law. A source-specific arithmetic theorem is still required for residual descent.
