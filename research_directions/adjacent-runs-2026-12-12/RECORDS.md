# A calibrated first passage on progressions of large ternary step

Write $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. Let
$S=20+27\mathbb N_0$ and let $F$ record first returns in the
index $k=(x-20)/27$, with 1 and 20 counted as zero and zero absorbing.
Use the constants

$$
\kappa=\log_2 3,\qquad \Delta=1-\kappa/2,\qquad
\mu=262143/34528,\qquad \rho=1/\kappa,\qquad
\lambda=1-H_2(\rho)=0.0500444728\ldots,
$$

where $H_2$ is binary entropy. The input from the rational Subspace
Theorem makes the starting scale of the estimates ineffective.

## The theorem

Take $x=3^p a+c$ over $N=2^\ell$ consecutive integer values of $a$,
where $p,\ell\ge0$ are integers, $c$ is any integer, and all $x>0$.
Put $B=\ell+\kappa p$, assume $\ell\ge\eta B$ for a fixed $\eta>0$,
and take $B\to\infty$. The width of the progression in ordinary
coordinates is of order $2^B$. Set

$$
\log_2 B\le h=o(B),\qquad b>0,\qquad \sigma\lambda>b+1/2 .
$$

Let $\tau$ be the first positive shortcut time to 1 or to an $S$
value at most

$$
Y(x)=(1+x2^{-B})2^{\sigma h}.
$$

Let $V_t$ count visits to $S$ at times $1,\ldots,t$. Apart from
a fraction $O(2^{-bh})$, uniformly over the translate and interval,

$$
\tau=\frac{B}{\Delta}+O(\sqrt{Bh}),\qquad
V_\tau=\frac{B}{\mu\Delta}+O(\sqrt{Bh}).
\tag{1}
$$

For starts in $S$ the number of $F$ steps differs from this visit
count by at most one. The same proof allows multiplication of the
target by any fixed positive constant. In particular when
$x\asymp2^B$ one may simply use $2^{\sigma h}$ as the threshold
on values or indices. For $h=\log_2 B$, one admissible choice is
$\sigma=10$, $b=0.0004$, since $10\lambda>0.5004$.
If $h/\log B\to\infty$, the requirement weakens to
$\sigma\lambda>b$.

There is simultaneous control of the
[one-bit statistics](../related-work-notes-2026-12-12/06-chang.md).
Among times $1\le i\le t$, let $M_t$ count those with at least one
odd input in the preceding two positions, using only time zero at
$i=1$. Let $E_t$ count the even inputs among these samples.
For $r=9,25$ let $D_{r,t}$ count visits to $S$ in these $t$ steps
with value $r$ modulo 32. On the same good set, for every
$0\le t\le\tau$,

$$
\begin{aligned}
o_t&=t/2+O(\sqrt{Bh}), & V_t&=t/\mu+O(\sqrt{Bh}),\\
M_t&=3t/4+O(\sqrt{Bh}), & E_t&=3t/8+O(\sqrt{Bh}),\\
D_{r,t}&=t/(32\mu)+O(\sqrt{Bh}).
\end{aligned}
\tag{2}
$$

Here $o_t$ counts odd inputs at times $0,\ldots,t-1$. In particular
at the passage $E_\tau/M_\tau$ and $D_{9,\tau}/(D_{9,\tau}+D_{25,\tau})$ differ from $1/2$ by
$O(\sqrt{h/B})$. All $O$ constants may depend on the fixed parameters.
The theorem allows several times as many steps as available free bits.

## The arithmetic estimate near the end of the descent

We use the [progression argument](../affine-coalescence-2026-12-12/DESCENT.md)
with a smaller margin in its arithmetic lemma. For
$t,s\ge1$, $0\le u\le CB$, $t,s\le CB$, the conditions

$$
s\le\ell-\gamma B,\qquad t+s\le\ell+\kappa u-1
\tag{3}
$$

suffice for the same $8N/2^s$ bound in any arc of length $2^{-s}$
for $\{3^u a/2^{t+s}+\beta\}$. Here $C,\gamma>0$ are fixed.

Indeed let $v=t+s$, $\alpha=3^u/2^v$. In the exclusion of
$1\le l\le2^s$, $|\alpha l-m|\le1/N$, we have $\alpha N\ge2$
and thus $m\ge1$. For $X=3^u l$, $Y=2^v m$, the same Subspace
Theorem product is bounded by $l/N\le2^{-\gamma B}$ and the
height by $2^{O(B)}$. Only finitely many projective directions
are possible. Along a hypothetical unbounded sequence,

$$
|1-X/Y|\le 1/(Nm)\to0.
$$

This forces $X=Y$ on a subsequence, impossible since $l<2^v$.
The rational grid argument in the linked lemma now applies verbatim.
The linear margin in $\ell-s$ remains essential to this proof.

For a trajectory define the logarithm of its linear multiplier
$P_t=\kappa o_t-t$ and the predicted scale $H_t=B+P_t$. Write

$$
T^t x=2^{P_t}x+A_t,\qquad
A_t=\tfrac12\sum_{0\le i<t,\ T^i x\ \text{odd}}2^{P_t-P_{i+1}} .
$$

A record is a time $t$ when $P_t=\min_{0\le i\le t}P_i$.
At a record $A_t\le t/2$. More generally for $t>0$, fix
$j=o_t$ and $s$ with $s\le\ell-\gamma B$ and
$s\le H_t-1$. Among the original parameters, the fraction having
this $j$, $A_t\le L$ and next $s$ parity bits in a set $\mathcal D$
is at most

$$
8(2+L)\, |\mathcal D|/2^s .
\tag{4}
$$

In fact a prescribed next word requires one residue of $T^t x$
modulo $2^s$. After division by $2^s$ the unknown correction costs
at most $2+L$ arcs in (3) with $u=p+j$. At $t=0$ the next word
is exactly uniform when $s\le\ell$. In particular (4) bounds a
joint event, without conditioning on a rare earlier history.

## Reaching the last $O(h)$ bits

Here and below times under consideration are at most $CB$, for
a sufficiently large fixed $C$. At any record with $H_t>Kh$ choose

$$
s=\left\lfloor\min(\ell,H_t)/2\right\rfloor
$$

with a large fixed $K$. For a formal fair word of length $s$, require
the deviations in (2) on all its prefixes to be at most
$D\sqrt{s h}$ up to bounded endpoint errors. The probability of
failure is $O(B^2 e^{-c_1D^2h})$ for an absolute $c_1>0$ when
$K$ is sufficiently large relative to $D$. Here are details.

* Odd counts use Hoeffding's inequality. The selection and selected
  even indicators are functions of three successive bits with means
  $3/4$ and $3/8$. Split the positions into three nonoverlapping
  families and apply the same inequality.
* For visits use the [renewal proof](../landing-dynamics-2026-12-12/TYPICAL.md)
  with the centered exponential moment bound
  $C_1\exp(C_1 k z^2)$ for $k\le s+1$ gaps, including the
  first delay. The first delay has a uniform exponential tail even
  from a nonunit since the first odd step enters the units. Choosing
  $|z|$ a sufficiently small constant times $D\sqrt{h/s}$ gives
  the stated tail by inverting the visit times as in that proof.
* For each of the 27 possible initial residues, the condition
  $T^i x\in S$ on a formal path is known from the bits before $i$.
  The label $T^i x\equiv r\pmod{32}$ requires one particular
  length-five word starting at $i$. Split positions by $i\bmod5$.
  In each family the indicator for the joint event minus $1/32$
  times the section indicator has conditional mean zero given all
  preceding bits. The bounded martingale difference inequality
  gives the same tail. Use the visit estimate and sum over the
  initial residues. Omitting all incomplete windows at block boundaries costs a
  bounded error per block.

Take the union over all prefixes. For actual inputs use (4) with
$L=CB$ and sum over $O(B^2)$ possible $t,j$. Choose $D$ large
enough that the total exception is $O(2^{-bh})$. Increasing $K$
afterwards makes $\kappa D\sqrt{sh}\le\Delta s/8$ for every block.

From a record take the prefix $u$ minimizing $P_{t+u}-P_t$ on
$0\le u\le s$. This prefix ends at another record. The prefix
scores differ from $-\Delta u$ by at most $\Delta s/8$, so
$u\ge s/2$ and the decrease of $H$ is at least $\Delta s/2$.
Iterate until $H\le Kh$. Since $H\le B$ at records and
$\ell\ge\eta B$, each decrease consumes at least a fixed fraction
of $H$. The chosen block lengths are bounded by a geometrically
decreasing sequence with initial term $B$. Consequently elapsed time
is $O(B)$ and the accumulated errors, including those on a partial
last block, are $O(\sqrt{Bh})$. Equivalently one can bound time
by $2B/\Delta$ from the decreases before applying the union bound.
At this stopping record $t_0$,

$$
Kh/2<H_{t_0}\le Kh,\qquad t_0=B/\Delta+O(\sqrt{Bh}),\qquad
A_{t_0}=O(h).
\tag{5}
$$

For the last claim, the last block has length between $Kh/2-1$
and $Kh$ since its starting scale is at most $2Kh$.
Its net decrease is at least $\Delta s/2$. This reduces the
inherited correction $O(B)$ to $O(1)$ by taking $K$ large.
The new terms cost at most $s/2$ at a record.

## The last records and the landing

Choose $\sigma'<\sigma$ and $\epsilon>0$ small enough that
$\sigma'\lambda'>b+1/2$, where

$$
\lambda'=\lambda-\epsilon\rho\log_2(\rho/(1-\rho)).
$$

For $h/\log B\to\infty$ use $b$ in place of $b+1/2$.
Take $K>2\sigma'$ in the preceding proof. At each record after
(5), while $H_t>\sigma'h$, try a block of length
$s=\lfloor H_t\rfloor-1$. Require its final score to be at most
$-\epsilon s$. As before take a prefix minimizing the score,
stopping at the **first** crossing of $H\le\sigma'h$ if sooner.
That crossing is itself a record with $\sigma'h-1<H\le\sigma'h$
since a downward step decreases $H$ by one. Every full trial
reduces $H$ by at least $\epsilon s$, so the additional time is
at most $Kh/\epsilon+Kh$. At every such record the correction
remains $O(h)$, since the inherited correction in (5) has multiplier at most one
from one record to another and there are only $O(h)$ new terms.

At the crossing record take one more block with the same length rule.
Now require some positive prefix ending in $S$ with score at most
$-\epsilon s$. For both sorts of trial the fraction of bad formal
words is $O(2^{-\lambda's})$. Indeed for every $0\le v\le s$,

$$
\Pr(\kappa o_v-v\ge-\epsilon s)
\le 2^{-\lambda v+(\lambda-\lambda')s}.
$$

This follows by counting the designated prefixes under Bernoulli
weights of odd probability $\rho$. For the last trial sum over the
time $v$ of the last positive visit to $S$, taking $v=0$ for no
visit. Absence of a later visit costs $O((4/5)^{s-v})$ independently
of the preceding bits given the residue. The [gap tail](../landing-dynamics-2026-12-12/LAW.md)
gives this from 20. Every other unit is reached from 20 by fewer
than 18 consecutive even steps without an earlier return. From a
nonunit sum over the first odd step. Since $(4/5)2^\lambda<1$,
the resulting geometric sum gives the claimed bound.

Apply (4) with $L=O(h)$ and take a union over the possible records.
By (5) there are $O(\sqrt{Bh})$ possible times, each with $O(h)$
possible odd counts because $H$ is in a window of width $Kh$.
Every trial has $s\ge\sigma'h-3$. Thus the total failure is

$$
O\big(\sqrt B\,h^{5/2}2^{-\lambda'\sigma'h}\big)
=O(2^{-bh}).
$$

At the last successful prefix the new multiplier is at most
$2^{-\epsilon s}$. The additive contribution within that prefix
is at most $(3/2)^s-1$, by iterating $y\mapsto(3y+1)/2$ from zero.
Thus the attained value is at most
$2^{-\epsilon s}(2^{\sigma'h-B}x+O(h))+(3/2)^s$,
which is below $Y(x)$ for large $B$, even with a fixed factor
reduction in $Y(x)$. An earlier hit on 1 already suffices.

Estimate (2) persists for the $O(h)$ additional times by bounded
increments. To see the lower bound in (1), discard the slice
$x<2^{B-(b+1)h}$, of relative size at most
$2^{-(b+1)h}+2^{-\ell}$. Then
$\log_2(x/Y(x))\ge B-O(h)$. Since
$T^t x\ge x2^{P_t}$ and $P_t=-\Delta t+O(\sqrt{Bh})$,
no qualifying passage is possible before
$B/\Delta-O(\sqrt{Bh})$. This proves (1) and (2).

## Adaptive starts, partners and sparse returns

For the [adaptive family](../sparse-descent-2026-12-12/adaptive/README.md)
$B_d$, put $Q_d=\lceil349d/700\rceil+19$. The starts $x=27k+20$
and their smaller partners $y=27(k-6)/9+20$ form progressions of
steps $3^{Q_d+3}$ and $3^{Q_d+1}$ respectively. Round the common
parameter interval up to a power of two by extending to the right,
at cost at most two in exceptional proportions. In either case
$B=d\kappa+O(1)$, $\ell=(d-Q_d)\kappa+O(1)$ and the starts are
comparable to $2^B$. Therefore **both** arms obey (1) and (2)
simultaneously, including the choice of target $d^{10}$ and
relative error probability $O(d^{-0.0004})$. This controls each
arm separately and does not assert that they meet.

For these starts or any starts $x\asymp2^B$, the
[seed theorem](../sparse-descent-2026-12-12/RECURRENT.md)
gives constants $C_0,D_0\ge1$ such that from $v$ a visit to 1
or an index of $\mathcal J\subseteq\mathcal A$ occurs within
$C_0(1+\log v)$ shortcut steps and at height at most $C_0v^{D_0}$.
Use the crossing record at scale $\sigma'h$ or an earlier hit on 1.
This gives the same calibrated clocks and statistics for first
passage to zero or an index of $\mathcal J$ below $2^{D_0\sigma h}$.
The extra time is $O(h)$ and the lower bound uses the same height
argument.
The clocks count shortcut steps and ordinary landings.

## A long interval free of adaptive returns

Let $\mathcal C$ be any fixed family of positive integers with
$O(M^\xi)$ members in every interval of $M$ consecutive integers,
for some $0<\xi<1$. The
[adaptive points](../index-restrictions-2026-12-12/SPARSE.md)
$27k+20$, $k\in\mathcal A$, satisfy this with $\xi=0.95$.
For a sufficiently large fixed $C_2$ put

$$
t_{\rm cut}=\max\left(0,\left\lceil
\frac{B-\ell/\xi+C_2\sqrt{Bh}}{\Delta}\right\rceil\right).
$$

Except for a fraction $O(2^{-bh})$, **no** $T^t x$ belongs to
$\mathcal C$ at any $t_{\rm cut}\le t\le t_0$, where $t_0$ is
the record in (5), with $K$ chosen sufficiently large. This holds
for arbitrary translates. The interval has length

$$
\frac{\min(B,\ell/\xi)}{\Delta}+O(\sqrt{Bh}).
$$

To prove this, add one test to each block preceding (5). Require that
every contiguous subword have multiplier at most $2^{Lh}$, where
$L>b+7$ is fixed. The expected multiplier of any fixed subword of
fair bits is one. Markov's inequality and the union over subwords
give formal failure probability $O(B^2 2^{-Lh})$. At the starting
record $A_t\le CB$, so (4) and the sum over starting times and
odd counts give $O(B^5 2^{-Lh})$ in total. At every intermediate
time the inherited correction and each new additive term are
multiplied by at most $2^{Lh}$. Thus throughout this part of the
trajectory $A_t\le R=2^{(L+2)h}$ for large $B$.

For $t$ in the stated interval the estimates up to (5) and the
record property give

$$
Kh/2<H_{t_0}\le H_t\le B-\Delta t+O(\sqrt{Bh})
\le \ell/\xi-\sqrt{Bh}
$$

by the choice of $C_2$. Fix $t,j=o_t$ in these ranges. All possible
values $2^{P_t}x+A_t$ with this correction bound lie in one interval
of length $O(2^{H_t})$ since the starting span is at most $2^B$ and
$K>2(L+2)$. Thus there are $O(2^{\xi H_t})$ possible endpoints in
$\mathcal C$. The linear part has slope $2^{H_t-\ell}$ in $a$,
so each endpoint requires at most $1+R2^{\ell-H_t}$ parameters.
Dividing by the full sample size bounds the exceptional fraction by

$$
O\big(2^{\xi H_t-\ell}+R2^{-(1-\xi)H_t}\big).
$$

Choose $K$ so large that $(1-\xi)K/2>L+b+5$. Summing over
$O(B^2)$ pairs proves the assertion. The bound on prefix errors
through (5) can be taken independent of increases in $K$, by
summing over the same geometric majorant for the block lengths.

**One strict adaptive descent.** Apply this exclusion with the
adaptive points as $\mathcal C$. For every retained start which is
adaptive and satisfies $x\asymp2^B$, take the last adaptive visit
before $t_{\rm cut}$, including time zero. Such a start has
$t_{\rm cut}>0$. Its last visit has value at least
$2^{\min(B,\ell/\xi)-O(\sqrt{Bh})}$ by the lower affine bound.
The next adaptive point or termination lies strictly after $t_0$.
Since $T^{t_0}x\le 2^{O(h)}$, the deterministic return estimate gives
this next point within $O(h)$ more steps, at size $2^{O(h)}$.
The orbit cannot terminate up to $t_0$, since all those values are
at least a constant times $2^{Kh/2}$.

Thus a **single** step of the first adaptive return map $G$ descends
strictly from the last large index, traversing at least

$$
\frac{\min(B,\ell/\xi)}{\mu\Delta}-O(\sqrt{Bh})
$$

ordinary landings by the simultaneous visit count through $t_0$.
The step ends at total shortcut time $B/\Delta+O(\sqrt{Bh})$.
It may be preceded by other adaptive steps. The exception is relative
to the whole progression. In the two adaptive arms above every
start qualifies, and this conclusion holds simultaneously with
$\ell/(\xi B)\to351/665$. Taking $h=\log_2 B$ lands at polynomial
size in the bit length. For this particular conclusion alone any
fixed $b>0$ works, with the degree depending on $b$. Only the
estimates through (5) and the exclusion are needed.

**Further sparse returns.** From any value $v$ one positive visit
to the seed set $\mathcal J$ or termination costs $O(1+\log v)$.
There is a fixed $D>1$ such that $1+\log_2 v$ increases by a factor
at most $D$ in this operation. Starting at the record (5) with
$x\asymp2^B$, one obtains $m$ such visits or termination in
$O(D^m h)$ further time and throughout at size $2^{O(D^m h)}$.
In particular $m=\lfloor\tfrac12\log_D(B/h)\rfloor$ still fits
the error window $O(\sqrt{Bh})$ in (1) and (2). This uses only
deterministic return bounds after the first descent.

## Four initial halvings

In the [four-halving case](../sparse-descent-2026-12-12/inverse/README.md)
write $x=16u\in S$, $u+1=2^r w$, $w$ odd, $r\ge8$. Restrict
$2^n\le x<2^{n+1}$ to any inherited class $u\equiv u_0\pmod{3^v}$
with $v\ge3$, $u_0\equiv8\pmod{27}$. Suppose

$$
n-r-\kappa v\ge\eta n.
$$

This includes any fixed inherited depth, such as the depth-39
obstruction with $u_0=224$, with $r\le(1-\eta')n$ for any fixed
$\eta'>0$ by choosing $\eta<\eta'$ and taking $n$ large.

The odd parameter satisfies $w\equiv2^{-r}(u_0+1)\pmod{3^v}$.
Separate its two classes modulo 4. In either class the bit
$b_*\in\{0,1\}$ making $3^{r+b_*}w\equiv1\pmod4$ is fixed.
The first landing takes $r+6$ shortcut steps and has value
$z=(3^{r+b_*}w-1)/4$. Consecutive $w$ differ by $4\cdot3^v$,
so consecutive $z$ differ by $3^{r+b_*+v}$. After rounding the
interval length up as before,

$$
\ell=n-r-\kappa v+O(1),\qquad
B=n+(\kappa-1)r+O(1),\qquad z\asymp2^B .
$$

With $B_*=n+(\kappa-1)r$ the first passage from $x$ to an index
at most $n^{10}$ therefore takes

$$
r+6+B_*/\Delta+O(\sqrt{n\log n})\quad\text{shortcut steps},
\qquad 1+B_*/(\mu\Delta)+O(\sqrt{n\log n})\quad\text{landings},
$$

outside an $O(n^{-0.0004})$ relative fraction. The one-bit estimates
apply to the segment starting at $z$. The initial forced odd run
must be counted separately. The same sparse-return conclusion
holds with target $n^{10D_0}$.

## The surviving three-halving progressions

The same argument applies to the two rows of the
[three-halving split](THREE.md), considered as progressions of
candidates. It makes no assumption that a candidate is a counterexample.
Take $x=8u$ in the same dyadic block, $u\equiv u_0\pmod{3^v}$,
$v\ge3$, $u_0\equiv16\pmod{27}$ and $n-r-\kappa v\ge\eta n$.
The rows use $a+1=2^r w$, $w$ odd, $3^r w\equiv3\pmod4$, with

| Row | $a$ | $r$ | $w$ modulo $3^{v'}$ | $v'$ |
|---|---|---|---|---|
| A | $u$ | $\ge6$ | $(u_0+1)2^{-r}$ | $v$ |
| B | $(3u+1)/4$ | $\ge7$ | $(3u_0+5)2^{-r-2}$ | $v+1$ |

The extra ternary digit in B follows from $2^{r+2}w=3u+5$.
In either row $w$ runs through a single class modulo $4\cdot3^{v'}$.
The first landing $z_0$ in the notation below takes $r+5$ shortcut
steps in A and $r+7$ in B. Its subsequent clocks to $n^{10}$ are
the same as those from $z$ above, with the same exceptional bound.

There is also a simultaneous conclusion for the companions. Set

$$
z_k=\frac{3^{r+1-2k}w-1}{4},\qquad
B_k=n+(\kappa-1)r-2\kappa k
$$

for $0\le k\le\lfloor(r+1)/2\rfloor$, including $k=-1$ in A.
These positive integers for large $n$ form progressions, one per
$k$, of step $3^{r+1-2k+v'}$. They have a common parameter length
with $\ell=n-r-\kappa v'+O(1)$. Uniformly, $\log_2 z_k=B_k+O(1)$,
$\ell+\kappa(r+1-2k+v')=B_k+O(1)$ and $B_k\asymp n$.
For the smallest exponents the starting value need not be in $S$.

Let $\tau_k$ count shortcut steps from $z_k$ to 1 or the first
$S$ value at most $n^{30}$. Since $30\lambda>1.5004$, use
$b=1.0004$ and sum over $O(n)$ indices. Except for an
$O(n^{-0.0004})$ relative fraction of the progression, simultaneously
for all these $k$,

$$
\tau_k=B_k/\Delta+O(\sqrt{n\log n}),\qquad
V_{\tau_k}(z_k)=B_k/(\mu\Delta)+O(\sqrt{n\log n}).
$$

If $T^i z_0=T^j z_k$ with $i\le\tau_0$, $j\le\tau_k$, the
remaining time to the common target is identical. Therefore

$$
i-j=\tau_0-\tau_k=2\kappa k/\Delta+O(\sqrt{n\log n}).
$$

For $k/\sqrt{n\log n}\to\infty$ this rules out equal clocks
before either passage on the retained sample. It does not exclude a
meeting with the indicated lag or after passage.

## Transfer at the slowly growing targets of D18

For ordinary starts $x=27k+20$ take $p=3$ on dyadic blocks of $k$.
Now $\ell=B-O(1)$ so $t_{\rm cut}=0$ eventually for the adaptive
points. Thus the **first** adaptive visit or termination is at the
two times in (1) and of size $2^{O(h)}$ outside the same exceptional
fraction. This conclusion uses neither first-passage transport nor
any assumption about a fixed target.

There is a complementary statement at arbitrarily slow scales under
the sampling laws of [guide D18](../../guide/parts/06_density.md).
Let $f(k)\to\infty$ with $\log f(k)=o(\log k)$. In logarithmic
density, passage to zero or to $\mathcal J$ below $f(k)$ takes
$(1/\Delta+o(1))\log_2 k$ shortcut steps and
$(1/(\mu\Delta)+o(1))\log_2 k$ ordinary landings. In fact, within
those same leading clocks there are either a termination or

$$
\left\lfloor\tfrac12\log_D\log_2 f(k)\right\rfloor
$$

successive $\mathcal J$ visits below $f(k)$. For natural density
use the additional comparison input of D18.

Apply D18 at $f$ for the lower bound and at
$g=2^{(\log_2 f)^{1/3}}$ for a starting point for the indicated
number of deterministic returns. These returns cost a total
$O((\log f)^{5/6})$ more shortcut steps and their bit lengths are
$O((\log f)^{5/6})$, proving the claim. The proportions in (2) also
hold with $o(\log k)$ error at these passages. Indeed (5) and its
prefix estimates hold on the dyadic blocks with $h=\log_2 B$,
hence outside a set of natural and logarithmic density zero for
each fixed tolerance. Moving the endpoints by $o(\log k)$
steps in probability changes the counts by $o(\log k)$ in probability.

## Scope of the estimates

For any growing target with logarithm $h=o(B)$ and
$h/\log B\to\infty$, the theorem permits any fixed positive
multiplier on $h$ in the exponent by choosing $b$ small enough.
It reaches explicit powers of $B$ as well. It leaves open the
[guide D18](../../guide/parts/06_density.md) range of arbitrarily
slow growth on these thin samples. At the last records the proof
pays for $O(\sqrt{Bh})$ possible times. Below the stated range
the entropy bound need not absorb that factor. The law of a reached
sparse index has no uniformity guarantee, so the theorem cannot
simply be reapplied there. The exceptional inputs and the original
pointwise problem remain open.
