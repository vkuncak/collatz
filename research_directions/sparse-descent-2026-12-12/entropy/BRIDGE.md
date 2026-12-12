# A two-sided bound below the one-word entropy exponent

Let $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$,
and let $o_j(x)$ count odd inputs in the first $j$ steps from $x$.
Set

$$
 \rho=\log_3 2,\qquad \varepsilon=10^{-4},\qquad
 v=\lfloor\rho s\rfloor,\qquad P=2^s,\qquad Q=3^v .
$$

**Theorem.** For each positive integer $s$, any interval of $2^{2s}$
consecutive integers contains $O(2^{1.89s})$ positive integers $y$
satisfying all three conditions below.

1. Some actual history ending at $y$ has exactly $v$ odd inputs and
   length at most $(1+\varepsilon)s$.
2. $o_j(y)\ge\rho j-\varepsilon s$ for every $1\le j\le s$ and
   $o_s(y)\le\rho s+\varepsilon s$.
3. $o_{2s}(y)-o_s(y)\ge(\rho-\varepsilon)s$.

The exponent in the interval length is $0.945$, strictly below
$H_2(\rho)=0.949955527\ldots$. The bound is uniform in the location
of the interval. An interval of length at most $2^{(2+\tau)s}$ for
$\tau\ge0$ costs at most a further factor $2\cdot2^{\tau s}$ by
subdivision. The proof is an ordinary mathematical argument. The
constant is ineffective because it uses the $p$-adic Subspace Theorem.
[The checker](check_bridge.py) verifies the numerical inequalities
and tests the finite identities.

## Why the two directions interact

The first $s$ forward parities leave few choices for the low $s$
binary digits $x$ of $y$. Once these digits are fixed, the next $s$
binary digits must pass **two** tests. The forward test constrains a
translate modulo $P$ and the past constrains a translate modulo $Q$.
Both tests have about $P^{0.95}$ possibilities. A large overlap would
be harmless for a single choice of $x$.

The key is that the difference of the translations cannot stay fixed
for many $x$. The proof uses the fact that a nearly balanced word has
small additive offset in its affine formula. Repetition of a translation
difference would then give an unexpectedly close pair of multiples of a
power of 2 and a power of 3. Having separated these differences, we can
average the overlaps. A bound on the additive energy of the forward
test gives a strict saving.

## 1. Writing both tests on one variable

For a parity word $w$ of length $j$ with $m$ ones, write its formal
composition as

$$
 T_w(t)=\frac{3^m t+F_w}{2^j},\qquad
 F_w=3^m\sum_{i:w_i=1}\frac{2^i}{3^{o_i+1}},
$$

where positions start at 0 and $o_i$ counts earlier ones. A word of
length $j$ corresponds to exactly one start modulo $2^j$. Indeed
adding $2^j$ preserves its parities and changes the endpoint by
$3^m$, so the two lifts give opposite next bits. Induction starts
with the empty word. In the other direction an endpoint of this
word lies in the single residue class $2^{-j}F_w\bmod 3^m$.

Let the interval start at $a$. Write

$$
 y=x+P(Z+z),\qquad 0\le x<P,\quad Z=\lfloor a/P\rfloor,\quad 0\le z\le P.
$$

Group the count by $m=o_s(y)=o_s(x)$ and set $L=3^m$.
Use $T(0)=0$ at a zero representative. Let $U$ be the set of low
representatives $x$ satisfying condition 2 with this $m$.
For $x\in U$ define

$$
 a_x=T^s(x),\quad F_x=P a_x-Lx,\qquad
 A_x=[L^{-1}a_x]_P,\quad B_x=[P^{-1}x]_Q,\quad d_x=A_x-B_x,
$$

where $[t]_M$ denotes the least nonnegative residue. We may assume
$s\ge2$, since bounded $s$ can be covered by the implied constant.
Define two sets of representatives, independent of $x$,

$$
 \begin{aligned}
 D&=\{0\le b<P:o_s([Lb]_P)\ge(\rho-\varepsilon)s\},\\
 C&=\{[P^{-1}2^{-j}F_w]_Q:\ |w|=j\le(1+\varepsilon)s,\
                      w\text{ has }v\text{ ones}\}.
 \end{aligned}
$$

Condition 3 and $T^s(y)=a_x+L(Z+z)$ give $b=[Z+z+A_x]_P\in D$.
Condition 1 gives $c=[Z+z+B_x]_Q\in C$.
Put $Z_P=[Z]_P$, $Z_Q=[Z]_Q$. Since $P/3<Q\le P$, we have

$$
 b-c=d_x+Z_P-Z_Q-iP+jQ,\qquad 0\le i\le2,\quad 0\le j\le4.
$$

Here $i,j$ are the quotients when reducing $Z_P+z+A_x$ and
$Z_Q+z+B_x$. For fixed $x,i,j$, the pair $(b,c)$ determines $z$.
Thus it is enough to bound, for any integer $h$,

$$
 \sum_{x\in U}r(d_x+h),\qquad
 r(t)=\#\{(b,c)\in D\times C:b-c=t\}.
 \tag{1}
$$

## 2. Few low representatives give the same translation difference

We claim that uniformly in $m$ and $d$,

$$
 \#\{x\in U:d_x=d\}=O(2^{0.001s}).
 \tag{2}
$$

By condition 2 and the formula for $F_x$,

$$
 P\,3^{-\varepsilon s}\le L\le P\,3^{\varepsilon s},
 \qquad 0\le F_x\le (s/3)L\,3^{\varepsilon s}
                    \le sP\,3^{2\varepsilon s}.
$$

The integers $u_x=(P B_x-x)/Q$ and $t_x=(L A_x-a_x)/P$ give

$$
 F_x=PLd_x+LQ u_x-P^2 t_x.
 \tag{3}
$$

Each $u_x$ lies in $(-3,P)$ and determines $x$ because
$x\equiv -Q u_x\bmod P$. For two different $x$ giving the same $d$,
write $u,t$ for the differences of their $u_x,t_x$. Then $u\ne0$.
Set $X=LQ u$ and $Y=P^2 t$. We have

$$
 0<|X-Y|\le sP\,3^{2\varepsilon s}.
 \tag{4}
$$

Equality $X=Y$ would force $P^2\mid u$ since $LQ$ is odd, impossible
for $s$ large. Also $|X|\ge LQ>P^2 3^{-1-\varepsilon s}$, so
$Y/X\to1$ uniformly as $s$ grows.

Suppose $|u|\le P\,2^{-0.001s}$. Apply Schlickewei's Subspace Theorem,
as stated in [Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098v1),
to the two independent forms $X-Y,X$ at infinity and $X,Y$ at each
of 2 and 3. The forms are fixed throughout. With $|p|_p=1/p$,
the product of the six absolute values is at most

$$
 \frac{|X-Y|\,|X|}{P^2 LQ}
 =\frac{|X-Y|\,|u|}{P^2}
 \le s\,3^{2\varepsilon s}2^{-0.001s}
 \le s\,2^{-0.0006s}.
$$

Here $P^2\mid Y$ and $LQ\mid X$. For all sufficiently large $s$ the
last bound is at most $\max(|X|,|Y|)^{-0.0001}$, since this height
is at most $2^{4s}$. The theorem puts every such pair on finitely many
fixed rational lines through the origin. This is impossible for
arbitrarily large $s$, since $Y/X$ approaches 1 and never equals 1.

Consequently the different $u_x$ for a given $d$ are separated by more
than $P\,2^{-0.001s}$ for all sufficiently large $s$. Packing them in
$(-3,P)$ proves (2).

## 3. The forward test has small additive energy

For a finite set $D$ of integers let $E(D)$ count ordered quadruples
in $D$ with $b_1+b_2=b_3+b_4$. Passing to the same equation modulo
$P$ only increases the count. Multiplying all four residues by $L$
permutes the group and preserves the equation. Thus it suffices to
bound the modular energy of the ordinary set with at least
$(\rho-\varepsilon)s$ odd inputs.

Build a solution one binary digit at a time. From any solution
modulo $2^i$, the four next lift bits satisfy one prescribed XOR,
and every such choice gives a solution modulo $2^{i+1}$. In each
coordinate the next parity of the trajectory equals the lift bit
XOR a fixed bit, by the parity bijection above. Thus the four next
parities also satisfy one XOR, depending on the node. For $w>1$,
weight a parity 1 by $w$ and a parity 0 by 1. The total factor
at a node is at most

$$
 \max(1+6w^2+w^4,\ 4w+4w^3)=1+6w^2+w^4,
$$

since the difference is $(w-1)^4$. Every quadruple of interest has
weight at least $w^{4(\rho-\varepsilon)s}$. Therefore

$$
 E(D)\le\big((1+6w^2+w^4)w^{-4(\rho-\varepsilon)}\big)^s .
$$

## 4. Summing the overlaps

Use $w=5/3$. The bounds $0.6309<\rho<0.631$ and the following rate
estimates can all be checked by integer powers, as in the checker.

$$
 \begin{aligned}
 |U| &\le (1+w)^s w^{-(\rho-\varepsilon)s}
                 \le 2^{0.9503s},\\
 |C| &\le \sum_{j=0}^{\lfloor(1+\varepsilon)s\rfloor}
                       (1+w)^j w^{-v}
                 = O(2^{0.9503s}),\\
 E(D)&\le 2^{2.8063s}.
 \end{aligned}
$$

The first two lines use the binary word count, and the second sum
is geometric. For the past set use the trivial $E(C)\le |C|^3$.
Expanding the square of $r$ and grouping by the common difference
$b-b'=c-c'$ gives $\sum_t r(t)^2\le\sqrt{E(D)E(C)}$ by
Cauchy–Schwarz. A second application to (1) and then (2) gives

$$
 \sum_{x\in U}r(d_x+h)
 \le |U|^{1/2}\Big(\max_d\#\{x\in U:d_x=d\}\Big)^{1/2}
            (E(D)E(C))^{1/4}
 =O(2^{1.88995s}).
$$

Indeed the exponent is
$(0.9503+0.001)/2+(2.8063+3\cdot0.9503)/4$.
The bounded number of quotient choices and the at most $s+1$
possible $m$ give $O(2^{1.89s})$ as claimed.
