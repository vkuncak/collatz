# A limit for the sum of distinct powers

[Guide](../guide/fall_clock.md#which-columns-matter) ·
[Finite power estimates](fall_clock.md#three-laws-for-the-same-discovery-time) ·
[Chapter 14](../lean/book/Chapter14.html) ·
[Exact examples](../research_directions/power-clocks-2026-12-14/records.txt)

We ask for one number. Start all rows below $2^t$, use the
shortcut map and stop at step $t$. Add the squares of the
different integers in this whole table. **Does dividing by
$10^t$ give a limit?** A geometric upper and lower bound would
still allow oscillation.

The answer below is yes. Two ideas make the proof work.

1. Group competing words by the number of rises. Compare
   a word only with those before it. Each comparison then
   survives when we append more bits. This gives a monotone
   threshold on the space of words.
2. When words are sampled with a fixed bias, the least
   starting point, as a fraction of its binary period, becomes
   uniform. This holds even after reading any fixed prefix.
   One source per word is enough.

## Statement and scope

Let $T(x)=x/2$ at even $x$ and $(3x+1)/2$ at odd $x$. Put

$$
 V_{N,t}=\{T^i(x):0\le x<N,\ 0\le i\le t\},\qquad
 W_p(N,t)=\sum_{y\in V_{N,t}}y^p .
$$

In particular, no integer contributes twice. Use natural logarithms.
For fixed real $p>1$ write

$$
 \alpha=\frac{1+3^p}{2^{p+1}}>1,\qquad
 q=\frac{3^p}{1+3^p},\qquad
 \beta=q\log 3-\log 2,\qquad
 \sigma=(\log3)\sqrt{q(1-q)}.
$$

**Theorem.** For every $p>1$ there is a constant $0<L_p<\infty$
such that whenever $t\to\infty$ and $N\ge c2^t$ for some fixed
$c>0$,

$$
 \frac{W_p(N,t)}{N^{p+1}\alpha^t}\longrightarrow L_p.
$$

The same $L_p$ works for every such $c$ and for arbitrary
partial periods. In particular $W_2(2^t,t)/10^t\to L_2$.
The [finite bounds](fall_clock.md#squares-and-the-contribution-of-the-maximum)
give $1/50\le L_2\le 5$.

The [formal proof](discovery_sums.md#above-one-the-last-column-has-a-positive-share)
also gives the inverse profile limit, the geometric law for
time left and an explicit expression $L_p=J_p/(1-\alpha^{-1})$.
It counts first discoveries directly. The original argument
below uses an assignment of words which can ignore the time
of first discovery.

### Joint distribution of height and time [NoLean]

Give $y$ probability $y^p/W_p(N,t)$, and write $J(y)$ for
its **first** column anywhere. Zero has probability zero.
There is a stronger statement. For each fixed integer $d\ge0$
and real $z$, with $\Phi$ the standard normal distribution
function,

$$
 \Pr\left(t-J(y)=d,\
 \frac{\log(y/N)-\beta t}{\sigma\sqrt t}\le z\right)
 \longrightarrow (1-\alpha^{-1})\alpha^{-d}\Phi(z).
$$

Thus the unused time tends to a geometric law, independent
in the limit of the centered and scaled log height. For squares
the limiting fraction contributed by the last column alone
is $1/5$, and the fraction seen through step $t-d$ tends to
$(4/5)^d$. This is a new question about distinct values, even
when the sampling rule is fixed in advance.

[The separate one-column theorem](discovery_mean.md) now
has a Lean proof for every $p>0$, with an exact positivity
threshold. The joint limit involving normal fluctuations is
still a written proof. [The finite bounds](../lean-mathlib/CollatzAnalysis/ThreeClocks.lean)
and the word lemmas identified below have Lean proofs.
[The uniformity proof in Lean](biased_sources.md) also handles
arbitrarily long prescribed prefixes and cutoffs chosen after
the first random letters are revealed.
The standard normal limit is used only for the distribution
of log heights. No convergence assumption about trajectories
enters any of the arguments.

## A biased parity experiment

A word $w$ of length $i$ has $h=h(w)$ rises and gives the line

$$
 y=\lambda_w x+\tau_w,\qquad
 \lambda_w=3^h/2^i,\qquad \tau_w=C(w)/2^i .
$$

Write $X(w)$ for the unique source in $[0,2^i)$ and $Y(w)$
for its endpoint. The parity correspondence is a bijection.
All sources and endpoints are
$X(w)+2^i j,\ Y(w)+3^h j$ with $j\ge0$ integral and
$0\le Y(w)<3^h$. Every endpoint satisfying the residue
test has a nonnegative source. See [RootPath](../lean/Collatz/RootPath.lean)
and [OnePeriod](../lean/Collatz/OnePeriod.lean).

An upper bound useful even when many competitors are present is

$$
 0\le\tau_w\le(3/2)^h-1 .
$$

In the evolution of the additive part a fall halves its
current nonnegative value. Deleting all falls can only increase it.
In particular
$0\le Y(w)/3^h-X(w)/2^i\le 2^{-h}$.
See [the integer inequality](../lean/Collatz/PrefixOrder.lean).

Choose the letters independently, with probability $q$ of a rise.
Here $0<q<1$ can be arbitrary. Only later will we use the special
choice for the power $p$.

### The source fills its interval

**Lemma.** As $i\to\infty$, $X(w)/2^i$ becomes uniform on $[0,1]$.
The assertion also holds conditional on any fixed leading word.
Moreover, with
$$
 Z_i=\frac{h(w)-qi}{\sqrt{i q(1-q)}},
$$
the pair $(X(w)/2^i,Z_i)$ tends in distribution to independent
uniform and standard normal variables. The same statements hold
with $Y(w)/3^{h(w)}$ in place of $X(w)/2^i$.

The separate uniform marginals now have
[Lean proofs](biased_sources.md#uniformity-with-an-arbitrary-prefix).
Here is a second proof that treats the rise count as well.

**Proof.** Fix $\ell\ge3$, and split the word as $uv$ with
$|v|=\ell$, $M=2^\ell$. With $H=h(u)$ the [high bits](../lean/Collatz/SourceDigits.lean)
of the source are given by

$$
 X(uv)=X(u)+2^{|u|}j,\quad 0\le j<M,\qquad
 j\equiv 3^{-H}(X(v)-Y(u))\pmod M .
$$

Indeed the source on the right reaches $Y(u)+3^H j$ after
$|u|$ steps. Requiring its residue to equal $X(v)$ gives
exactly the low bits needed for $v$. In particular
$|X(uv)/2^i-j/M|\le 1/M$.

For fixed $\ell$, the multiplier $A=3^{-H}\bmod M$
tends to the uniform law on the subgroup generated by 3.
The order is $2^{\ell-2}$. This follows by successively squaring
$3^2=9$ as in [PowerLift](../lean/Collatz/PowerLift.lean).
The number $H$ tends to uniform modulo this order. For each
nontrivial character $\zeta$ of the cyclic group the expectation
of $\zeta^H$ is $(1-q+q\zeta)^{|u|}$, which tends to zero.
Fixing the first few letters only multiplies the corresponding
expectation for the remaining letters by a unit complex number.

There is a dependence to respect. The translation $-A Y(u)$
can be correlated with $A$. Average the **absolute value** of
each Fourier coefficient before using the mixing of $A$.
Let $\nu$ be the law of $X(v)$ on the residues modulo $M$,
$e(r)=\exp(2\pi\mathrm{i}r)$ and
$\widehat\nu(k)=\sum_x\nu(x)e(kx/M)$. For any function $B$
of $u$ with $|B|\le1$ and fixed nonzero integer $k$,

$$
 \left|\mathbb E\,B(u)e(kj/M)\right|
 \le\mathbb E|\widehat\nu(kA)|
 \le\left(\mathbb E|\widehat\nu(kA)|^2\right)^{1/2}.
$$

As $|u|\to\infty$ the last expectation **inside** the root
tends to an average over $M/4$ residues. Multiplication by
$k$ has fibers of size at most $|k|$. By finite orthogonality,

$$
 \frac4M\sum_{a\in\langle3\rangle}|\widehat\nu(ka)|^2
 \le\frac{4|k|}M\sum_{j=0}^{M-1}|\widehat\nu(j)|^2
 =4|k|\sum_x\nu(x)^2
 =4|k|(q^2+(1-q)^2)^\ell .
$$

For the last equality use the bijection for $v$ and multiply
the one-letter collision probabilities. Let $\ell$ tend to
infinity **after** $i$. Replacing $j/M$ by the true source
fraction costs at most $2\pi |k|/M$.

Taking $B=1$ gives uniformity by the Fourier criterion on the
circle. Endpoints have zero mass under the limit. For the joint
statement take
$B(u)=\exp(\mathrm{i}r(H-q|u|)/\sqrt{i q(1-q)})$ for each
fixed real $r$. The omitted $\ell$ letters change this factor
by $O_{q,r}(\ell/\sqrt i)$. The nonzero integer modes still
vanish and the zero mode has the classical binomial limit.
These coefficients determine the product law. Indeed the real
marginals are tight, and on any subsequential limit, Fourier
uniqueness first on the real line and then on the circle
identifies the probabilities on rectangles. All these arguments
survive any fixed prefix. Finally $h(w)\to\infty$ in probability,
so the estimate for $\tau_w$ proves the endpoint version. ∎

## Ordering the competitors

For words $v,w$ write $v\prec w$ if its triple
$(h(v),|v|,C(v))$ is smaller in lexicographic order. The triple
determines the word by [injectivity of the affine constant](../lean/Collatz/WordCredit.lean)
at fixed length and rise count. Say $v$ **covers** $w$ if
every admissible endpoint of $w$ is admissible for $v$ before
imposing any size restriction on the start.

If $v\prec w$ then $h(v)\le h(w)$. The residue modulus of $v$
divides that of $w$. Consequently either $v$ covers $w$, or
the two words have no common endpoint at all. In particular
checking $Y(w)$ is enough.

Fix a nonnegative integer $d$, interpreted for now as room
above a **word length**. For a word $w$ of length $i$ define

$$
 B_d(w)=\min\left(1,\max_v \frac{\lambda_v}{\lambda_w}\right),
 \quad
 v\prec w,\quad |v|\le i+d,\quad v\text{ covers }w,
$$

where the maximum includes zero. Appending the same word $a$
preserves the comparison and the ratio. For the last component
of the comparison use
$C(wa)=3^{h(a)}C(w)+2^i C(a)$. For coverage, any realization
of $wa$ splits into a realization of $w$ followed by $a$.
At the intermediate value one can substitute $v$ and follow
the same suffix. The budget $|v|\le i+d$ is preserved as well.
These word properties are proved in [PrefixOrder](../lean/Collatz/PrefixOrder.lean).

Thus $B_d(w)\le B_d(wa)$. On an infinite sequence of independent
letters write $B_d^\infty$ for the pointwise limit of $B_d$ on
its prefixes. It lies in $[0,1]$. This argument needs no estimate
on how long it takes to find the most restrictive competitor.

### The exact interval of winning values

At deadline $t$ assign each $y\in V_{N,t}$ to the **first word
in this order** with a source below $N$ reaching $y$. This word
need not be the first in time. There is just one source along it.
Fix $i=t-d$, a word $w$ of length $i$, and put
$$
 b=N/2^i,\qquad r=Y(w)/3^{h(w)},\qquad
 u_j=\frac{r+j}{b}=\frac{Y(w)+3^{h(w)}j}{N\lambda_w}.
$$

The eligible endpoints assigned to $w$ are exactly those $j\ge0$
satisfying
$$
 \max_v\left(\frac{\lambda_v}{\lambda_w}
       +\frac{\tau_v}{N\lambda_w}\right)
 \le u_j < 1 + \frac{\tau_w}{N\lambda_w}.
$$
The competitors are as in $B_d$, including zero as a lower bound
but with **no clipping**. Indeed a competing word already supplies
the endpoint precisely when its source is below $N$, equivalently
$y<N\lambda_v+\tau_v$. This also fixes the endpoint conventions
when a source is exactly $N$.

For $N\ge c2^t$, $b\ge c$ and all relevant words $v$ including
$w$,
$$
 0\le \tau_v/(N\lambda_w)\le 2^{-h(w)}/b.
$$
This follows from $h(v)\le h(w)$ and $N\lambda_w=b3^{h(w)}$.
The exact interval consequently differs from $[B_d(w),1)$
only within $2^{-h(w)}/b$ of its two ends. This remains true
when the uncut maximum exceeds one and the clipped interval
is empty.

## Passing to the limit at a fixed distance from the end

Use $q=3^p/(1+3^p)$ from now on. Let $A_{i,d}$ be the weight
assigned to words of length $i$ at deadline $i+d$. We suppress
$N,p$ in this notation. Exactly
$$
 \frac{A_{i,d}}{N^{p+1}\alpha^i}
 =\mathbb E_q\left[\frac1b\sum_{j\text{ assigned}} u_j^p\right].
$$
Indeed the probability of $w$ is $3^{p h(w)}/(1+3^p)^i$.
Substitution gives the claimed coefficient of each summand.
The expression inside the expectation is bounded by a constant
depending only on $c,p$. There are at most $b+1$ possible
sources in the interval for each word, and $u_j\le1+1/c$.

We claim that, for every fixed $d$, the last expectation tends to

$$
 a_{p,d}=\mathbb E_q\int_{B_d^\infty}^{1}u^p\,du
  =\frac{\mathbb E_q[1-(B_d^\infty)^{p+1}]}{p+1}.
$$

Pass to any subsequence on which $b$ tends to a limit in
$[c,\infty]$.

* If $b\to\infty$, the grid spacing is $1/b$ and the endpoint
  error is at most one spacing. The sum is a Riemann sum with
  error tending to zero uniformly in the possible endpoints and
  shifts. Bounded convergence then gives the claim.
* If $b\to b_0<\infty$, use the source lemma for
  $r=Y(w)/3^{h(w)}$. In fact $(B_d(w),r)$ tends to
  $(B_d^\infty,U)$ with $U$ independent uniform. To see this,
  replace the first coordinate by its value on a fixed prefix of
  length $m$. The lemma conditional on that prefix then applies.
  For $i\ge m$ the expected change in the first coordinate is
  at most $\mathbb E(B_d^\infty-B_d(w_{1:m}))$, tending to zero
  as $m\to\infty$. This proves the joint assertion by testing
  bounded Lipschitz functions. The same argument includes $Z_i$,
  independent in the limit of both coordinates.

  Only a bounded number of $j$ are possible. The endpoint error
  tends to zero in probability. For each $j$, $(U+j)/b_0$ equals
  either limiting boundary with probability zero, by independence.
  Hence the expectation converges to the expected finite grid
  sum with those limiting boundaries. For each fixed $B\in[0,1]$
  its integral over $U$ is exactly
  $$
   \int_0^1\frac{1}{b_0}\sum_{j\ge0}
     \mathbf 1_{\{B\le (r+j)/b_0<1\}}
       ((r+j)/b_0)^p\,dr
     =\int_B^1 u^p\,du .
  $$
  The unit intervals $[j,j+1)$ tile the positive half-line.

Both cases give the same number, proving the claim for all $b$.
The joint assertion with $Z_i$ is also valid when $b\to\infty$.
Use the same fixed-prefix approximation for the integral and
the ordinary binomial limit.

### Identifying the constant from the earlier profile

Recall $U_t(y)=\max\{\lambda_w:|w|\le t,\ w\text{ admits }y\}$
on the $3^t$ residue classes, including the empty word. Process
the words in the order above. On the entire root class of $w$
the increase of the $(p+1)$-st power of this maximum is
$\lambda_w^{p+1}(1-B_d(w)^{p+1})$. The fraction of roots in
that class is $3^{-h(w)}$. Start with maximum zero before
processing any word. This gives the exact identity
$$
 \frac{3^{-t}\sum_{y<3^t}U_t(y)^{p+1}}{(p+1)\alpha^t}
 =
 \sum_{d=0}^t \alpha^{-d}
    \frac{\mathbb E_q[1-B_d(w_{1:t-d})^{p+1}]}{p+1}.
$$

Thus the constant can be expressed in two ways
$$
 L_p=\sum_{d=0}^\infty \alpha^{-d}a_{p,d}
 =\lim_{t\to\infty}
 \frac{3^{-t}\sum_{y<3^t}U_t(y)^{p+1}}{(p+1)\alpha^t}.
$$
The geometric series dominates both this identity and the actual
sum over $A_{i,d}$ above. For the latter, first sum over a fixed
finite number of distances $d$ and then bound the rest using the
uniform bound on the grid sums. It follows that the normalized
actual sum tends to $L_p$, independently of the cutoff sequence.
Positivity follows by taking $N=2^t$ in the
[lower bound from disjoint slots](fall_clock.md#why-the-final-columns-matter-for-large-powers).
This also gives
$$
 \frac{1}{5(1+3^p)}\le L_p\le
 \frac{\alpha}{(p+1)(\alpha-1)} .
$$
The numerical [checks](../research_directions/power-clocks-2026-12-14/records.txt)
compare the actual and profile sums. They do not estimate
a rate of convergence.

## The clock and the height together

First sample by the weight on **positive** $y$. On a word of
length $i=t-d$ with assigned index $j$,
$$
 \log(y/N)=\beta i+\sigma\sqrt i\,Z_i+\log u_j .
$$
The contribution to the normalized grid sum of all $u_j\le\eta$
is at most $(1+1/c)\eta^p$. For fixed $\eta>0$, on the remaining
grid points $\log u_j$ is bounded. Thus on the scale $\sqrt t$
the last term disappears, first letting $t$ grow with $d$ fixed
and then letting $\eta$ decrease to zero. The joint convergence
proved above, continuity of the normal distribution and geometric
domination in $d$ show that the normalized sum restricted to
$\log(y/N)\le\beta t+z\sigma\sqrt t$ tends to $L_p\Phi(z)$.
One may replace $z$ by any sequence tending to it by monotonicity.

Now return to the **actual first appearance**. The event
$t-J(y)\ge d$ picks exactly $V_{N,t-d}$. Keep the same $N$
and the same height cutoff. On replacing $t$ by $t-d$ in the
normalization of log height the standardized cutoff still tends
to $z$. The corresponding joint probability therefore tends to
$\alpha^{-d}\Phi(z)$. Subtract the same expression for $d+1$
to obtain the asserted joint law. In particular no assumption
that the assigned word is the earliest occurrence is needed. ∎

## Relation to earlier work and limits of the argument

The parity bijection, the affine formula, finite Fourier
orthogonality and the binomial central limit theorem are
classical inputs. Compare [Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944)
for multiplier models and [Tao](https://arxiv.org/abs/1909.03562)
for mixing in a different use of random parity data. The source
lemma above uses characters modulo powers of **two**, with
the random odd multiplier supplied by the earlier letters.
It gives weak uniformity on the real interval. It does not
assert uniformity of the entire discrete law, which still
has the masses of a biased product. We have not surveyed
every possible prior version of this mixing observation.

The comparison with the inverse profile concerns all distinct
values from the initial interval. No random assumption about
the dynamics is used. The argument uses $p>1$ in summing the
end columns. At $p=1$ they all matter on the scale of $t$.
The error proof uses $N/2^t$ bounded below and gives no sharp
rate. The result does not give an upper bound on the length
of a hypothetical cycle or on the height of one exceptional
trajectory beyond the elementary implications of the total.
