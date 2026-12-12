# How long is a landing, and how much does it change the input?

Use the shortcut map $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$
on odd inputs. Start in $S=20+27\mathbb Z_{\ge0}$. Write $\tau(x)$
for the first **positive** shortcut time at which the orbit reaches
$S$ or 1 and $L(x)=T^{\tau(x)}x$. These are the
[Lean functions `gap` and `landing`](../../lean/Collatz/Return.lean).
One step of $L$ counts as one landing, however large the gap.

Choose $x$ uniformly from $S\cap(N,2N]$ and let $N$ tend to infinity.
The limits are

| Quantity | Limit |
|---|---:|
| Mean shortcut steps per landing | $262143/34528\approx 7.59219$ |
| Fraction with $L(x)<x$ | $0.661332742116731\ldots$ |
| Mean $\log_2(L(x)/x)$ | $-1.5755209565\ldots$ |
| Geometric mean of $L(x)/x$ | $0.3355219469\ldots$ |
| Arithmetic mean of $L(x)/x$ | $1$ |

The last two rows differ because rare long odd runs produce large
increases. The second moment of the ratio even diverges. Below we
give the exact transition in the order of the moment. The results
are about averages over starting integers. They supply no randomness
assumption on a single orbit.

## Theorem 1. The return words and their exact distribution

Write $e(w),o(w)$ for the numbers of even and odd inputs in a binary
word $w$ and $|w|=e(w)+o(w)$. On residues coprime to 3 modulo 27
use the labeled transitions

$$
r\xrightarrow{0}14r,\qquad r\xrightarrow{1}14(3r+1)\pmod {27}.
$$

The factor 14 inverts 2. Let $\mathcal W$ contain all nonempty words
starting at residue 20 and first returning there at their last letter.
Define

$$
A(u)=u+u^2+u^3+u^4+u^7+u^{10},\qquad
F(u,v)=\sum_{w\in\mathcal W}u^{e(w)}v^{o(w)}.
$$

Then

$$
1-F(u,v)=\frac{(1-u-v)(1+u+\cdots+u^{17})}
{(1-v)(1-v A(u))}. \tag{1}
$$

A given finite list $w_1,\ldots,w_j$ of these words occurs as the
first $j$ landings on exactly **one** class of $(x-20)/27$ modulo
$2^{|w_1|+\cdots+|w_j|}$. The limiting distribution of the words
for any fixed number of landings is the product of the single-word
law $\Pr(w)=2^{-|w|}$. The probability of reaching 1 within those
landings tends to zero. These assertions hold in relative natural
density in $S$ as well as on the indicated blocks.

**Proof of the series.** Let $M$ be the 18 by 18 matrix that adds
weight $u$ to the even edge of each row and $v$ to the odd edge.
Parallel edges contribute both weights. Delete 20 to obtain $Q$.
Decomposition of paths from 20 to 20 at successive returns gives

$$
[(I-M)^{-1}]_{20,20}=1+F+F^2+\cdots=\frac1{1-F}.
$$

The cofactor formula gives (1) using the following polynomial identities.

$$
\begin{aligned}
\det(I-M)&=(1-u-v)(1+u+\cdots+u^{17}),\\
\det(I-Q)&=(1-v)(1-v A(u)),\\
\det(I-C)&=1-v A(u),
\end{aligned}
$$

where $C$ is the restriction to the 15 residues other than $20,13,26$.
The last two identities agree because, after removing 20, the edges
from 26 stay there or go to 13, and 13 has no remaining successors.

The [exact checker](check_law.py) verifies all three identities by
integer polynomial arithmetic. In the determinant of $I-M$, for
example, take each row in order. Choose its diagonal entry $1$ or
one of the two labeled entries $-u,-v$, forbidding reuse of columns.
Multiply by $-1$ once for each previously chosen column to the right
of the new one. Summing over all choices is the Leibniz formula.
Retaining only the set of columns already used suffices to compute
the remaining sum. This exhausts the coefficient calculation.

**Proof of the integer transfer.** Every length-$t$ binary word is
realized by exactly one residue of $x\bmod 2^t$. Indeed on a fixed
prefix of length $i$ the iterate is $(3^o x+B)/2^i$ for an integer
$B\ge0$. Shifting $x$ by $2^i$ preserves the prefix and changes that
iterate by the odd integer $3^o$, so the two lifts have opposite
next parities. Since 27 is odd, the same coding holds in the
parameter $(x-20)/27$.

Apply this coding to the concatenated word. All its prescribed
residue visits are actual. An earlier hit on 1 would trap the path
in $1,2$ forever, contradicting the final visit to 20 modulo 27.
Thus there are no exceptional small lifts in any such class.
Its relative density is exactly the product of the word weights.

Formula (1) gives $F(1/2,1/2)=1$ by increasing the common argument
from zero. The denominator is positive throughout this interval.
Consequently the weights of all lists of a fixed length sum to one.
Finite subcollections account for arbitrarily close to full mass,
so the distribution converges even in total variation. This also
bounds the chance of reaching 1 before the prescribed number of
visits. The order of quantifiers matters. The initial integer tends
to infinity while the number of visits remains fixed.

### Exact gap tail

Let $a_t$ count the length-$t$ prefixes avoiding residue 20 at times
$1,\ldots,t$, starting at 20. The empty prefix counts once. Put
$B(z)=z A(z)$. Every nonempty extension of a surviving prefix
either survives or returns, so

$$
\sum_{t\ge0} a_t z^t=\frac{1-F(z,z)}{1-2z}
=\frac{1+z+\cdots+z^{17}}{(1-z)(1-B(z))}. \tag{2}
$$

For the limiting law write $\tau=|w|$. Then
$\Pr(\tau>t)=a_t/2^t$. The positive root $r$ of $B(r)=1$ satisfies
$0.643578100494<r<0.643578100495$. It is simple and is the only
pole of smallest modulus in (2). Indeed equality in
$|B(z)|\le B(|z|)$ at a root on that circle forces both $z^2$ and
$z^3$ positive real. Thus by partial fractions

$$
a_t\sim\frac{1+r+\cdots+r^{17}}{(1-r)r B'(r)}\,r^{-t}.
$$

In particular $a_t=O((8/5)^t)$ and the probability of no return
through $t$ decays exponentially. The exact first-return counts for
$t=1,\ldots,9$ are $0,0,1,2,4,8,13,21,35$. The limiting gap has
probability $1/8$ at each of 3, 4, 5 and 6.

### One-step descent and drift

Write $m(w)=3^{o(w)}/2^{|w|}$, the affine multiplier of the word.
Neither a word nor any nonempty concatenation has multiplier one,
by unique factorization. On a fixed return class the ratio $L(x)/x$
tends to $m(w)$. Thus the limiting fraction with $L(x)<x$ is exactly
$\Pr(m<1)$, by the finite subcollection argument. The same reasoning
applies to the product of the multipliers after any fixed number of
landings.

For a certified numerical enclosure, keep counts indexed by current
residue and odd count. Start with one empty word at 20. At each depth
extend each surviving entry by both letters. Remove returns and
classify them by the comparison of $3^o$ with $2^t$. The weight of
surviving prefixes bounds the unanswered part. At depth 256 the
[integer calculation](check_law.py) gives

$$
\frac{661332742116731024350313932}{10^{27}}
<\Pr(m<1)<
\frac{661332742116731024350313933}{10^{27}}.
$$

Put $\kappa=\log_2 3$. Formula (2) at $z=1/2$ gives the mean gap.
Differentiating (1) on the two coordinates at $(1/2,1/2)$ gives

$$
\mathbb E\tau=\frac{262143}{34528},\quad
\mathbb E e=\mathbb E o=\tfrac12\mathbb E\tau,\quad
\mathbb E\log_2 m=(\kappa/2-1)\mathbb E\tau. \tag{3}
$$

The exponential tail justifies differentiation. In contrast,
$\mathbb E m=F(1/4,3/4)=1$. This evaluation converges since both
denominator factors stay nonzero on scaling the arguments by a
common complex number of modulus at most one. Transferring these
unbounded observables to averages over actual integers requires
additional estimates.

## Theorem 2. Averages on positive integer inputs

Let $\mathbb E_N$ denote the uniform average on $S\cap(N,2N]$,
$\tau(x)$ the actual gap including a possible stop at 1, and
$Y(x)=L(x)/x$. The gap, odd count, even count and $\log_2 Y(x)$
converge in all fixed polynomial moments to the corresponding
observables in (3). For $s\ge0$ put

$$
u_s=2^{-1-s},\qquad v_s=\frac{(3/2)^s}{2},\qquad
s_*=\frac1{\kappa-1}.
$$

The ratio moments obey

$$
\begin{aligned}
\mathbb E_N Y^s&\longrightarrow F(u_s,v_s) &&(0\le s<s_*),\\
\mathbb E_N Y^s&=\Theta(\log N) &&(s=s_*),\\
\mathbb E_N Y^s&=\Theta_s(N^{s(\kappa-1)-1}) &&(s>s_*).
\end{aligned} \tag{4}
$$

For $1\le s<s_*$ the error in the first line is
$O_s(N^{s(\kappa-1)-1})$. In particular

$$
\mathbb E_N Y=1+O(N^{\kappa-2}).
$$

All limiting statements and growth orders also hold on the initial
interval $S\cap[1,N]$ by summing dyadic blocks. In the two growing
cases the last block alone gives the lower bound.

### Preliminary bounds valid for each start

We use only two deterministic estimates. The gap is $O(\log(2x))$
and $L(y)\le C_0 y^\kappa$ also for positive intermediate states
$y$ outside $S$. Here is a direct proof from the
[rank weights](../../lean/Collatz/Rank.lean). On the residues
modulo 27 use weights

| Residues | Weight |
|---|---:|
| $1,7,19,25$ | 48 |
| $2,11,14,23$ | 28 |
| $4,8,17,22$ | 16 |
| $5,10,16$ | 64 |
| multiples of 3 | 128 |
| $13,20,26$ | 4 |

Take the initial positive step. Until the first visit to 1 or
residues $13,20,26$, the product of state and weight decreases by a
uniform geometric factor. Indeed, inserting the two residue successors
in the table, for current and following weights $w,w'$ one has
$w'<2w$ for an even input and $5w'<3w$ for an odd input in the
first five rows. The actual odd step has ratio at most $5/3$
above 1. Taking the maximum over these finitely many ratios gives a
factor strictly below one. Thus there are $O(\log(2y))$ steps in
this part of the path and all its values are $O(y)$.

Residue 13 goes to 20 in a single step. At residue 26 and value $z$
the odd run lasts $b=v_2(z+1)$ steps, because each odd step
multiplies the shifted state by $3/2$. It stays in residue 26
until the next even input, which leads to 13. Also
$(3/2)^b(z+1)\le(z+1)^\kappa$. This proves both estimates.

### The part visible in the initial binary digits

Let $k=\lfloor\log_2 N\rfloor$, $M=\#(S\cap(N,2N])=N/27+O(1)$.
No start here can reach 1 by time $k$, since $T^i x\ge x/2^i>1$
for $0\le i\le k$. A prescribed word of length $t\le k$ occurs on
$M2^{-t}+O(1)$ starts. The error has absolute value at most one,
so its empirical probability is $O(2^{-t})$ uniformly in this range.
In particular the proportion surviving through $k$ is
$O((4/5)^k)$ by (2).

The gap and counts are $O(\log N)$, as is $|\log_2 Y|$ since a
step changes the value by a factor in $[1/2,2]$. Thus the part
beyond $k$ contributes $o(1)$ to every fixed polynomial moment of
these quantities. Up to $k$ the contribution from length $t$ is
bounded by a polynomial in $t$ times $\Pr(\tau=t)$, which is
summable. For fixed $t$ use ordinary class counting and the limit
$Y\to m(w)$ on each class. This proves the moment assertion for
gaps, counts and log ratios.

For any prefix of length $t$ we have

$$
m(w)x\le T^t x\le m(w)(x+2^t-1).
$$

Indeed each odd letter at index $i$ starting from zero adds
$2^i$ times a power of three to the numerator, with that power
at most $3^{o(w)}$. For $t\le k$ the relative correction to the
leading term is at most $2^t/N$. Define

$$
h_t(s)=\sum_{\substack{w\in\mathcal W\\ |w|=t}}2^{-t}m(w)^s
=[z^t] F(zu_s,zv_s).
$$

Counting each class with its rounding error and using
$(1+a)^s=1+O_s(a)$ on $0\le a\le1$ gives

$$
\mathbb E_N\!\left[Y^s\,\mathbf1_{\tau(x)\le k}\right]
=\sum_{t\le k}h_t(s)
+O_s\left(N^{-1}\sum_{t\le k}2^t h_t(s)\right). \tag{5}
$$

For $s\ge1$, $h_t(s)\sim c_s v_s^t$ for some $c_s>0$. In (1)
the factor $1-zv_s$ vanishes at $1/v_s$, with no cancellation
because $u_s/v_s=3^{-s}>0$. On $|z|\le1/v_s$ the other factor
cannot vanish, since $|zv_s A(zu_s)|\le A(3^{-s})\le A(1/3)<1$.
The simple pole gives the asserted asymptotic by partial fractions.
As $2v_s>1$, the error in (5) is $O_s(v_s^k)$.

### Rare long gaps and the moment transition

It remains to control ratios for $\tau(x)>k$. Simply multiplying
the probability of this event by the worst possible ratio loses
too much. We separate out the odd self-loop at residue 26.

Stop the prefix at the first arrival at residue 26 or at time $k$,
whichever comes first. Call this word $p$ and write $y=T^{|p|}x$.
For large $N$ the word is nonempty and all its interior residues
belong to the 15 states of $C$. Indeed 13 has only the predecessor 26
among the units. After reaching 26 before time $k$, the only ways
to avoid 20 through $k$ are to keep taking odd steps or to take
odd steps followed by a single final even step. Thus each $p$
accounts for at most two length-$k$ words and hence $O(1)$ starts
in the block.

At this positive prefix endpoint we have $L(x)=L(y)$ because
no stop has occurred. Since $2^{|p|}\le N$,

$$
y\le 3N m(p),\qquad
Y(x)^s\le C_s N^{s(\kappa-1)}m(p)^{\kappa s}.
$$

For $s\ge1$, the sum of $m(p)^{\kappa s}$ over **all** such
prefixes of arbitrary finite length is bounded independently of
$k$. To see this, give even and odd letters the weights
$u=2^{-\kappa s}$ and $v=(3/2)^{\kappa s}$. Then

$$
v A(u)\le\frac{(3/4)^{\kappa s}}{1-2^{-\kappa s}}
\le\frac32(3/4)^{3/2}<1 .
$$

The weighted paths inside $C$ sum to a finite matrix. In fact
$\det(I-z C)=1-zv A(zu)$ has no zero on $|z|\le1$,
so each entry of the power series for $(I-z C)^{-1}$ converges
at one. The first and final edges add only finitely many choices.
We have proved

$$
\mathbb E_N\!\left[Y^s\,\mathbf1_{\tau(x)>k}\right]
=O_s\left(N^{s(\kappa-1)-1}\right)=O_s(v_s^k)
\qquad(s\ge1). \tag{6}
$$

For $1\le s<s_*$, summing (5) and (6) and bounding the omitted
geometric tail gives (4). At $s=s_*$ the sum in (5) is of order
$k$, while both errors are bounded. Above the threshold the upper
bound is $O_s(v_s^k)$. For the matching lower bound in (5), keep
only $t=k-6$. Every class at this depth occurs at least
$\tfrac12 M2^{-t}$ times for large $N$, and $Y\ge m(w)$.
Thus its contribution summed over words of that depth is at least
$\tfrac12 h_{k-6}(s)$.

Finally $0\le s<1$ follows from the fixed-word limit and uniform
integrability. For $D\ge1$, the contribution from $Y>D$ is bounded
by $D^{s-1}\mathbb E_N Y$, uniformly small by the established
first-moment result. The same bound holds for the symbolic multiplier
using $\mathbb E m=1$. This completes the proof.

### How often can a landing increase the input by a factor of $z$?

There are absolute constants $c,C_1,C_2>0$ such that, for all large
$N$ and $1\le z\le cN^{\kappa-1}$,

$$
C_1 z^{-s_*}\ \le\ \Pr_N(Y\ge z)\ \le\ C_2 z^{-s_*},
\qquad s_*=\frac1{\log_2(3/2)}\approx1.70951 .
$$

Here $\Pr_N$ uses the same block as $\mathbb E_N$. The upper bound
holds for every $z\ge1$. Under the limiting word law both bounds
hold for $m$ at every $z\ge1$.

**Proof.** In a random word, stop at the first positive visit to
either 20 or 26, obtaining a prefix $p$. Its interior states lie in
$C$, so

$$
\sum_p 2^{-|p|} m(p)^{s_*}<\infty
$$

by the same matrix argument as for (6), now with $u_{s_*}=3^{-s_*}$
and $v_{s_*}=1$. Indeed $A(3^{-s_*})<1$. At 20 the word is complete.
At 26 the remaining letters consist of $b$ odd steps, an even step
and either letter. Conditional on $p$, $\Pr(b\ge j)=2^{-j}$ for
integers $j\ge0$ by the fair word weights. The remaining multiplier
is at most $(3/2)^b$. Thus in either case the conditional chance of
$m\ge z$ is at most $(m(p)/z)^{s_*}$. Summing gives the symbolic
upper bound. For integer starts with $\tau(x)\le k$, use $Y\le2m$
and the uniform bound $O(2^{-|w|})$ on the probability of each
class. For $\tau(x)>k$, use (6) at $s=s_*$ and Markov's inequality.

For the lower bound take $n=\lceil\log_{3/2}(4z)\rceil$. The word
$1^n00$ visits $17$, then $26$, stays at $26$ until the two even
steps take it to $13$ and $20$, and has multiplier $(3/2)^n/4\ge z$.
Its weight $2^{-n-2}$ is at least a constant times $z^{-s_*}$.
Taking $c=(3/2)^{-10}/4$ ensures $n+2\le k-6$ throughout the
claimed block range. Hence its class has at least half this weight
on the block, and $Y\ge m$ there.

### What the negative drift does imply

For $0<s<1$, strict concavity gives $F(u_s,v_s)=\mathbb E m^s<1$
since the multiplier is nonconstant and has mean one. The relative
density of inputs with $L^j(x)\ge x$ for any **fixed** $j\ge1$ is at
most $F(u_s,v_s)^j$. Indeed each list eventually has the comparison
given by its product of multipliers, and Markov's inequality applies
to that product under the limiting word law. In particular almost
every start in $S$ eventually drops below its original value.
The argument permits exceptional individual starts and gives no
universal descent theorem.

Run `python3 -B check_law.py` in this directory to reproduce the
polynomial identities, pole bracket, mean gap and descent enclosure.
These checks use integer and rational arithmetic. The probability
limits and moment bounds above are ordinary proofs.
