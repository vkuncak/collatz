# Requiring optimality at every prefix

Use the shortcut map $T$, with $T(x)=x/2$ on even inputs and
$T(x)=(3x+1)/2$ on odd ones. Balance is the number of odd inputs
minus the number of even inputs. Starting at $x=9n-1$ for $n>0$,
stop at the **first** hit of balance $k\ge1$. If the trajectory hits
1 first, discard this start. Otherwise the endpoint is $9m-1$ where
$m=P^k(n)$ for the [record map](../shifted-runs-2026-12-12/RECORD.md).

Consider three nested sets of positive indices.

* $K_k$ consists of the least positive sources for each positive
  $k$-th record, as in [the previous rate theorem](../inverse-competition-2026-12-13/RATE.md).
* $M_k$ requires membership in $K_k$ and the following additional
  property. At **every** shortcut prefix up to and including the
  record, the number of odd inputs is minimal over all paths from
  a positive section source $9j-1$ to that same state with that
  same balance.
* $L_k$ requires membership in $M_k$ and also that the original
  source index $n$ be minimal in every one of those comparisons.

The alternative paths can overshoot the prescribed balance earlier.
They can have arbitrary length. The source and odd-count minima in
$L_k$ must both be attained by the given path. These comparisons
keep the same initial point throughout. They make no assertion about
paths starting at the interior points.

Write $A_k$ for any one of these three sets. Denote by $A_k^+$ the
further restriction that **every shortcut value starting from
$u=4n-1$ is at least $u$ through the record**. The first two steps
are odd and give $T^2(u)=9n-1$. The floor includes both endpoints.
This is a restriction relevant to a least shortcut counterexample.

## Results

Put $\kappa=\log_2 3$, $\alpha=1/\kappa$, $\delta=2\alpha-1$ and
write $H_2$ for binary entropy in bits. Define
$$
 H_2(p_*)=\kappa p_*,\qquad 1/2<p_*<1,\qquad
 R=2^{(H_2(p_*)-1)/(2p_*-1)}=0.8958590683\ldots ,
$$
$$
 \rho=2^{H_2(\alpha)-1},\qquad
 \eta=\rho^{1/\delta}=0.8759303612\ldots,\qquad
 F_k=\eta^k k^{-3/2},\qquad T_k=(k+2)/\delta .
$$

**Theorem 1.** The natural densities exist and
$$
 \lim_{k\to\infty}d(A_k)^{1/k}=R.
$$
For every real $X\ge1$ and integer $k\ge1$,
$$
 |A_k\cap[1,X]|=X d(A_k)+O\!\left(3^{(k+\log_2 X)/2}\right).
 \tag{1}
$$
Thus neither of the two extra prefix requirements changes the
exponential rate. The relative error is exponentially small in
$\log X$ for $k\le(2p_*-1-\varepsilon)\log_2 X$ with any fixed
$\varepsilon>0$.

**Theorem 2.** With the physical floor the density is a finite
dyadic sum $D_k=d(A_k^+)$. Uniformly for $X\ge1$ and $k\ge1$,
$$
 |A_k^+\cap[1,X]|=X D_k+O(2^{T_k} F_k),\qquad D_k\ll F_k .
 \tag{2}
$$
Using [rStation manuscript 178/v1, Theorem 1](https://rstation.ai/problems/collatz/papers/178/v1)
also gives $D_k\gg F_k$. With that input, the relative error in
(2) is $O(2^{T_k}/X)$. In particular the counts have order $X F_k$
through $k\le\delta\log_2 X-C$ for a sufficiently large absolute
constant $C$. The proof of (2) and of the upper bound is independent
of that manuscript.

All implied constants in (1) and (2) are absolute. The formulas
remain valid for small $X$ even where their errors exceed the main
terms. The floor concerns the whole shortcut segment. A large
terminal ratio alone need not impose it.

## Prefix comparisons and finite words

For a word $W$ with $h$ odd steps and $E=h-k$ even steps ending at
balance $k$, let $t=h+E$. Its formula in the physical coordinate is
$$
 9m-1=g(W)(9n-1+D(W)),\qquad
 g(W)=2^k(3/4)^h,\qquad
 D(W)=\sum_{a=1}^h 2^{p_a}/3^a ,
 \tag{3}
$$
where $p_a$ is the zero-based position of the $a$-th odd input.
All words used as original paths first hit $k$ at the end. Each
such word gives one binary class in $n$ modulo $2^t$ and one
ternary class in $m$ modulo $3^h$. Indeed the last zero, if any,
is followed by at least two ones, restoring $8\bmod9$ at the end.
All ones preserve the section. The ordinary affine lifting formula
gives the two strides. No earlier 1 can reach that section.

For arbitrary words of the same balance, possibly overshooting,
there is either one such terminal class or none. Explicitly the
inverse source is an integer congruent to $-1\bmod9$ precisely if
$$
 9\cdot3^h\mid 2^t(9m-1)-3^h D(W)+3^h .
$$
If this condition holds, every positive $m$ in the class has a
positive section predecessor along the word. Inverting the last
step, any denominator three from an illegal odd inverse would
persist under all earlier inverses. Every legal inverse preserves
positivity. Thus the class test needs no large-input proviso.

A saving of odd count or of initial index at a prefix gives the
same saving at the end by appending the actual suffix. Conversely
the terminal comparison is among the prefix tests. It therefore
suffices to impose the unrestricted tests at the endpoint.

We use the following finite rule for a first-hit word of odd
count $h$ on its terminal class.

1. Exclude any word with fewer odd inputs reaching the class.
   Compare first hits for $K_k$ and unrestricted words for $M_k,L_k$.
2. At the same odd count exclude any larger $D$ reaching the
   class. Compare first hits for $K_k,M_k$ and unrestricted words
   for $L_k$.

Both tests depend only on the terminal class modulo $3^h$.
At most one first-hit word per terminal class and odd count
passes. Equal offsets with equal length and odd count would give
the same inverse input, which determines its own word.

**Why longer paths do not disrupt this rule far out.** A minimum
source for either the first-hit or the unrestricted comparison
stays at balance at least $-1$. If a prefix reached $-2$, its next
return to zero would end with two odd steps and hence be in the
section. The nonempty balanced prefix strictly contracts $x+1$.
Indeed the odd multiplier is $3/2$, and the even multiplier is at
most $3/5$ since no even input can be 2 on a path to this section.
Restarting there preserves the final balance and preserves the
first-hit condition when required. This is a smaller source.

In this strip $p_a\le 2a-1$ and $p_a\le a-1+E$, giving
$D(W)<3(4/3)^E$ by a geometric sum, as in
[the offset bound (4)](../inverse-competition-2026-12-13/COMPETITION.md).
Consequently the finite rule agrees with the actual test whenever
$$
 x=9n-1>12(4/3)^E .
 \tag{4}
$$
For necessity, an actual member is a first-hit minimum and hence
in the strip. Any shorter rival has physical source at most
$(3/4)(x+D(W))<x$. Ties are ordered exactly by (3).
For sufficiency, a smaller rival can be replaced by a minimum
source $x'<x$ in the relevant comparison. It must have $h+r$
odds for some $r\ge1$. The strip estimate on that rival gives
$$
 x\le x+D(W)=(3/4)^r(x'+D')<(3/4)x+3(4/3)^E,
$$
contradicting (4). For $M_k$ the only source comparison needed
here is the first-hit one.

## Proof of Theorem 1

Up to an odd-count cutoff $H\ge k$, the finite rule describes
disjoint binary classes, at most $\sum_{h=k}^H3^h=O(3^H)$ of
them. Their count through $X$ differs from $X$ times their
total density by $O(3^H)$. The exceptions to (4) for these
lengths together cost $O((4/3)^{H-k})$ starts.

For the tail $h>H$ the actual sources have distinct terminal
indices by membership in $K_k$. By (3) and the strip bound
all those indices from $n\le X$ satisfy
$$
 m\le 2^k(3/4)^H X+O((3/2)^k).
$$
This holds uniformly even for unbounded $h$, since
$2^k(3/4)^h(4/3)^{h-k}=(3/2)^k$.
Taking $X$ to infinity and then $H$ to infinity gives the
density as the sum of the class densities, with tail at most
$2^k(3/4)^H$. Taking instead $H=\lfloor(k+\log_2 X)/2\rfloor$
proves (1). If $X<2^k$ the error already exceeds $X$.

For the lower rate let $B(k,t)$ count the distinct terminal
classes among first hits at time $t=2h-k$. Partition these
classes by the least odd count $a\le h$ over unrestricted
balance-$k$ competitors. At that minimum take the largest
offset. For each $a$ let $b_a$ count winning terminal classes
modulo $3^a$ in the entire unrestricted search at that odd
count, without requiring a first hit. Then
$$
 B(k,t)\le\sum_{a=k}^h 3^{h-a} b_a .
$$
Each winning word at $a$ prescribes a distinct source class
modulo $2^{2a-k}$. Truncate it at its first hit of $k$. That
prefix passes both unrestricted tests. A shorter or better
tied rival at the prefix endpoint would improve the winning
word by splicing. Hence the starting index of every sufficiently
large lift belongs to $L_k$ by (4). Thus $b_a2^{k-2a}\le d(L_k)$ at each $a$.
It follows that
$$
 B(k,t)2^{-t}
 \le \sum_{a=k}^h (3/4)^{h-a} b_a 2^{k-2a}
 \le 4d(L_k).
$$
The [fixed-count exponent and optimization](../inverse-competition-2026-12-13/RATE.md)
give the root $R$ for the maximum of the left side over $t$.
The upper bound follows from $L_k\subseteq M_k\subseteq K_k$.
Finally $\log_2 R=(p_*\kappa-1)/(2p_*-1)$ gives the relative
range in (1) upon division by $Xd(A_k)$.

## Proof of Theorem 2

Use the word from $u=4n-1$ including the first two ones. It first
hits balance $K=k+2$ at time $J=t+2$. For its first $i$ bits
write $o_i$ for the odd count, $S_i=o_i-\alpha i$ and
$g_i=3^{S_i}$. Define a finite family by the preceding finite
rule on the section word, requiring also $S_i>0$ for $1\le i\le J$.
The last condition implies $J<T_k$ since $2S_J=K-\delta J$.
Such words give the physical floor. Conversely for each fixed
word a negative $S_i$ fails the floor for all sufficiently large
lifts. Zero is impossible at positive time by irrationality.
Let $D_k$ be the sum of $2^{2-J}$ over the finite family.

We first count a slightly larger set of words with a weight for
the additive correction. For $J\ge K$ and $s=(K-\delta J)/2\ge-1$,
write $\mathcal B_J$ for the event over all $2^J$ words (before restricting
the initial two bits) that $S_i\ge-1$ through $J$ and
$S_J=s$. Here $D(W)$ in (3) is taken on the **full** word
from $u$. For some absolute $c>0$ we have
$$
 2^{-J}\sum_{W\in\mathcal B_J}(1+D(W))
 \ll F_k e^{-cs}.
 \tag{5}
$$

To see this use independent bits with probability $\alpha$ of one.
For a centered walk $Z=S$ or $-S$, each $\lambda>0$ satisfies
$$
 \mathbb E[e^{-\lambda Z_j}\mathbf1_{\{\min_{i\le j}Z_i\ge0\}}]
 \ll_\lambda (1+j)^{-3/2}
$$
by [the weighted ballot estimate (1)](../inverse-competition-2026-12-13/LOWER.md).
A walk starting at $a\ge-1$ and ending at $b\ge-1$ at time $j$
while staying above or at $-1$ has probability at most
$$
 C_\lambda e^{\lambda(a+b+2)}(1+j)^{-3/2}.
$$
Split at its minimum $y$, reversing and negating the increments
before the split. Both pieces stay nonnegative and their endpoint
sum is $a+b-2y\le a+b+2$. Apply the weighted estimate to both
independent pieces for each possible split time, dropping the
endpoint restrictions after inserting the weights. Sum over
split times by convolution of $(1+j)^{-3/2}$ with itself.

Now $D(W)\le\frac13\sum_{i<J}3^{-S_i}$. Split at $i$ and sum
over its possible heights $a\ge-1$ in a translate of the integers.
The two estimates for the pieces give the summable factor
$3^{-a}e^{2\lambda a}$ for $2\lambda<\log 3$. Another convolution
gives $\mathbb E[(1+D(W))\mathbf1_{\mathcal B_J}]
\ll_\lambda e^{\lambda s}(1+J)^{-3/2}$.
Changing to fair bits multiplies the mass by
$$
 \rho^J\left(\frac{\alpha}{1-\alpha}\right)^{-s}
 =\eta^K\exp\!\left(-s\left[\log\frac{\alpha}{1-\alpha}
                        +2\log\eta\right]\right).
$$
The bracket is positive, equal to
$-\log(4\alpha(1-\alpha))/\delta$. Choose $\lambda$ smaller
than it and than $(\log3)/2$. This proves (5).

Because $s$ decreases on a fixed mesh $\delta/2$ as $J$ increases,
(5) gives $D_k\ll F_k$. It also bounds the number of words
and their total offset in this larger family by $O(2^{T_k}F_k)$.

It remains to compare actual inputs to the finite family. Discard
$u\le C(3/2)^k$ for a sufficiently large absolute $C$. This costs
$O(2^{T_k}F_k)$ since $2^{1/\delta}\eta>3/2$. Whenever the physical
floor holds, the product of all correction factors through $i$
steps is at most $\exp(i/(3u))$. Thus $S_i\ge-i/(3u\log3)$.
In particular through time $\lfloor T_k+2/\delta\rfloor+1$ or
the first hit, whichever comes first, $S_i\ge-1$ by our choice
of $C$. At that time the balance $\delta i+2S_i$ would exceed
$K$ if there had been no hit. Hence $J\le T_k+2/\delta$.
For this whole range
$$
 E=(J-K)/2\le \frac{\kappa-1}{2-\kappa}K+O(1).
$$
Therefore (4) holds after the same initial discard, increasing
$C$ if needed.

The only remaining mismatch is a physical floor despite some
$g_i<1$. The integer gap $2^i-3^{o_i}\ge1$ and (3) on the
prefix give $u\le2^i D(W)\le2^J D(W)$. The possible $u$ for
this word are spaced by $2^J$, so at most $1+D(W)$ are exceptional.
Sum by (5). Rounding each finite class in the count through $X$
costs at most one more per word. This proves (2), including the
density assertion on taking $X\to\infty$.

For the lower bound use manuscript 178/v1, Theorem 1, with
$r=\lceil T_k\rceil$. The positive integers $u$ for which no
smaller positive start ever visits any of their first $r+1$ states
have density $\gg\rho^r(1+r)^{-3/2}$. Apart from $u=1$, they
begin with two odd steps and do not fall below $u$ through $r$.
For fixed $r$ and sufficiently large $u$, all prefix multipliers
then exceed one. Thus balance reaches $K$ by $r$. No smaller
section source can meet any prefix, since its corresponding
$4j-1$ would be a smaller visitor. Nor can a shorter equal-balance
path to the endpoint exist for large $u$ by (3), since its slope
exceeds the actual one by at least $4/3$. This gives membership
in $L_k^+$. Passing from $u=4n-1$ to $n$ multiplies that density
by four. The claimed lower bound follows.

These are population statements. Even optimality at every measured
prefix and the physical floor leave exponentially many possible
sources near the bit threshold. They do not decide whether a fixed
source survives forever.
