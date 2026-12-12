# Typical landing times and descent over a growing number of jumps

Start at $x\in S=20+27\mathbb Z_{\ge0}$. The shortcut $T$ sends an even
input to $x/2$ and an odd one to $(3x+1)/2$. The map $L$ returns the first
value in $S\cup\{1\}$ reached after at least one shortcut step. Write
$\sigma_j(x)$ for the number of shortcut steps used by $j$ successive
landings, so $\sigma_0=0$ and $L^j x=T^{\sigma_j(x)}x$. This is
[`landingTime` in Lean](../../lean/Collatz/Landing.lean).

Put
$$
 \kappa=\log_2 3,\qquad \Delta=1-\kappa/2,\qquad
 \mu=\frac{262143}{34528},\qquad d=\Delta\mu=1.5755209565\ldots .
$$

The [return-word law](LAW.md) describes any **fixed** number of landings
as the input grows. Here we control **linearly many** landings in the bit
length, including trajectories that use far more shortcut steps than
the number of available binary digits. The arithmetic input is
[Theorem E and its proof](../affine-coalescence-2026-12-12/DESCENT.md),
which use the rational Subspace Theorem.

## Theorem. Landing times and heights

Take $x$ uniformly in $S\cap[2^B,2^{B+1})$ for integers $B\to\infty$.
For every fixed $0<c<1/d=0.6347106941\ldots$ and $\epsilon>0$, outside
a relative fraction $O(e^{-b B})$ for some $b>0$, all integers
$0\le j\le cB$ simultaneously satisfy
$$
 L^j x\in S,\qquad
 |\sigma_j(x)-\mu j|<\epsilon B,\qquad
 \big|\log_2 L^j x-(B-dj)\big|<\epsilon B. \tag{1}
$$

For every fixed $0<\theta<1$ define
$H_\theta(x)=\min\{j\ge 1:L^j x\le x^\theta\}$, with value infinity
if there is no such jump. For every $\epsilon>0$,
$$
 \left|H_\theta(x)-\frac{1-\theta}{d}B\right|<\epsilon B \tag{2}
$$
outside an exponentially small relative fraction. For instance the first
landing at or below $\sqrt{x}$ typically takes about $0.31736 B$ jumps.
The exceptional exponents may depend on the fixed parameters.

## 1. Visits on formal binary words

For positive $m$ write
$$
 V_t(m)=\#\{i:1\le i\le t,\ T^i m\equiv20\pmod{27}\}.
$$
Visits at time zero are excluded. On a word of formal parity bits
starting at a unit residue $a$ modulo 27, define $V_t^{(a)}$ by the same
count using the transitions $r\mapsto14r$ for 0 and
$r\mapsto14(3r+1)$ for 1, both modulo 27. Both preserve the units.

**Word estimate.** Fix $C,\eta>0$. Among words of length $s\le CB$,
the fraction for which
$$
 |V_u^{(a)}-u/\mu|\ge\eta B
 \quad\text{for some unit }a\text{ and some }0\le u\le s \tag{3}
$$
is $O(e^{-\lambda B})$ for some $\lambda=\lambda(C,\eta)>0$.

To prove it, use an infinite sequence of independent fair bits. The delay
$D_a$ to the first positive visit has a uniform exponential tail. Indeed
2 has order 18 modulo 27, as $2^9\equiv-1$ and $2^6\not\equiv1$.
Thus 18 consecutive zero bits force a visit from every unit, giving
$\Pr(D_a>18q)\le(1-2^{-18})^q$ by disjoint blocks. After the visit
the unused bits are still independent fair bits, by conditioning on
the exact finite prefix ending there. Hence the $k$th visit time is
$$
 U_k=D_a+G_2+\cdots+G_k ,
$$
where all summands are independent and each $G_i$ has the law of
$D_{20}$, of mean $\mu$ by [equation (3) of the return-word law](LAW.md).

For either sign and sufficiently small $z>0$, the exponential moments
give
$$
 \mathbb E\exp(\pm z(U_k-k\mu))\le K\exp(K k z^2).
$$
Indeed the centered return gap has zero linear term in its moment
generating function, and the first factor is uniformly bounded over
the 18 possible initial residues. For $k\le CB+1$, choosing $z$ small
enough in terms of $C,\eta$ and applying Markov's inequality bounds
$\Pr(|U_k-k\mu|\ge\mu\eta B/2)$ exponentially in $B$.

If $V_u^{(a)}\ge u/\mu+\eta B$, take $k=\lceil u/\mu+\eta B\rceil$.
Then $k\le u$ and $U_k\le u\le k\mu-\mu\eta B$. If
$V_u^{(a)}\le u/\mu-\eta B$, take $k=\lfloor u/\mu-\eta B\rfloor+1$.
Then $1\le k\le u+1$ and $U_k>u\ge k\mu+\mu\eta B-\mu$.
For large $B$ either event is covered by the preceding bound.
Summing over prefix times and initial residues proves (3) with a
possibly smaller exponent.

## 2. Transferring the visit count to progressions

Under the hypotheses of Theorem E, take $m=3^p a+c_0>0$ on any
interval of $N=2^\ell$ consecutive integer parameters $a$, with integers
$0\le p,\ell,F\le CB$ and
$$
 \ell\ge\rho B,\qquad \ell+\kappa p-\Delta F\ge\rho B
$$
for fixed $C,\rho>0$. For any fixed $\delta,\nu,\zeta>0$, apart from
$O(N e^{-b B})$ parameters, every $m$ coprime to 3 satisfies
simultaneously for $0\le t\le F$
$$
 \begin{aligned}
 |o_t(m)-t/2|&<\delta B,\\
 0\le T^t m-3^{o_t(m)}m/2^t&\le 2^{\zeta B},\\
 |V_t(m)-t/\mu|&<\nu B.
 \end{aligned} \tag{4}
$$
Here $o_t$ counts odd inputs in the first $t$ steps. The constants are
uniform over the interval and the translate $c_0$.

We give the modification to the [block proof of Theorem E](../affine-coalescence-2026-12-12/DESCENT.md).
Split the horizon into at most $J=J(C,\rho)$ blocks of length
$\lfloor\rho B/4\rfloor$, shortening the last as needed. Choose
$J\beta<\min(\delta,\rho/(4\kappa))$ and $J\eta<\nu$, both positive.
Reject a block if any prefix has odd count off half its length by
at least $\beta B$, or if the block is in the bad word set (3).
Taking the union over all initial residues in (3) makes this a
single set of words independent of the preceding history.

Keep the suffix test from Theorem E. For a word $w$, let $W(w)$ be
the maximum of $\kappa o(v)-|v|$ over its suffixes, including the
empty suffix. Before block $i+1$, the retained history has
$W\le R_i=(2^i-1)rB$. Reject the block if **any prefix** has
$W>R_i+rB$. Subadditivity under concatenation gives $W\le R_{i+1}$
also at every intermediate time of the retained extension.

For $t$ previous steps, $j=o_t(m)$, and next block length $s$,
the odd-count tests ensure
$$
 \ell+\kappa(p+j)-t
 \ge \ell+\kappa p-\Delta t-\kappa J\beta B\ge3\rho B/4 .
$$
Thus $s\le\ell-\rho B/2$ and $t+s\le\ell+\kappa(p+j)-\rho B/2$.
For $t>0$, equation (6) of Theorem E bounds the discarded fraction
of the **original** sample by $8(t+1)(2+t2^{R_i})$ times the formal
bad word fraction. At $t=0$ the count is exactly uniform since
$3^p$ is odd and $s\le\ell$. With the prefix and suffix bounds of
Theorem E and the new estimate (3), the loss per block is at most
$$
 \operatorname{poly}(B)
 \left(2^{-rB}
       +2^{R_i}e^{-2\beta^2B/C}
       +2^{R_i}e^{-\lambda B}\right).
$$
Choose $r>0$ so small that
$$
 (2^J-1)r<\min\left(\zeta/2,\frac{\beta^2}{C\ln 2},
                              \frac{\lambda}{2\ln 2}\right).
$$
All losses are exponentially small. The affine correction at any
time is bounded by $t2^{R_J}\le2^{\zeta B}$ for large $B$. Prefix
deviations add across complete blocks and the last partial block.
Since each block counts visits strictly after its starting time,
each visit contributes exactly once. This proves (4). No independence
of actual successive blocks was used.

## 3. Inverting the visit count

Fix $0<C<1/\Delta=4.8188416793\ldots$ and $F=\lfloor CB\rfloor$.
For the stated dyadic sample take $p=3$, $c_0=20$. The allowed
parameters $a$ form an interval of length $M=2^B/27+O(1)$. Extend it
to the right to the least power-of-two length $2^\ell\ge M$.
This costs a factor at most two in exceptional proportions. We have
$\ell=B+O(1)$ and $\ell+\kappa p-\Delta F=(1-\Delta C)B+O(1)$,
so (4) applies with a fixed positive $\rho$ and an enlarged upper
bound on $p,\ell,F$ if needed.

For every fixed $\alpha,\nu>0$ it follows that outside an exponentially
small fraction, simultaneously for $0\le t\le F$,
$$
 T^t x>1,\qquad
 |\log_2 T^t x-(B-\Delta t)|<\alpha B,\qquad
 |V_t(x)-t/\mu|<\nu B. \tag{5}
$$
Indeed choose $\kappa\delta<\min(\alpha/2,(1-\Delta C)/4)$ and
$\zeta<(1-\Delta C)/4$. The logarithm of the leading term in (4)
is $\log_2 x-\Delta t+\kappa(o_t-t/2)$. It is at least
$3(1-\Delta C)B/4$, so the additive correction changes its logarithm
by $o(1)$ uniformly. Also $B\le\log_2 x<B+1$.

Given $c$ in (1), choose $\mu c<C<1/\Delta$. Choose $\nu,\alpha>0$
so that $C/\mu-\nu>c$, $\mu\nu<\epsilon$, and
$\alpha+\Delta\mu\nu<\epsilon$. By (5), $V_F(x)\ge\lfloor cB\rfloor$
for all sufficiently large $B$. Since 1 has never occurred, the
successive positive visits are precisely the successive landing
times through $F$, as in [`landing_time_iff`](../../lean/Collatz/Landing.lean).
Consequently $V_{\sigma_j(x)}(x)=j$ and $\sigma_j(x)\le F$ for all
$j\le cB$. Substituting into (5) gives (1).

Finally put $a_\theta=(1-\theta)/d$ and choose $a_\theta<c<1/d$.
Take $0<h<\min(a_\theta,c-a_\theta,\epsilon/2)$ and use (1) with
height error below $dhB/2$. At every $j\le(a_\theta-h)B$, the height
in bits exceeds $\theta B+dhB/2>\theta\log_2 x$ eventually. At
$j=\lceil(a_\theta+h)B\rceil$ it is below $\theta B-dhB/2$.
These bounds locate the **first** crossing and give (2) after rounding.

The margin $1-\Delta C>0$ is essential in this argument. We get a
lower bound of $cB$ jumps before reaching 1 for almost all these
starts, for every fixed $c<1/d$. The estimates leave open the time
to reach 1, whether every start reaches it, and the behavior of an
individual exceptional trajectory.
