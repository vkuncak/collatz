# 8. Counting odd predecessors from free tuples

Chunlei Liu, [*Counting the Collatz numbers*](https://arxiv.org/abs/2512.13760v2),
[version 2](https://arxiv.org/pdf/2512.13760v2), 17 December 2025.
The PDF title is *Counting Collatz Numbers*. All section and lemma
numbers for Liu refer to this version.

**Assessment.** The numerical lower bound in Theorem 1.5 is true.
The unique encoding in Lemma 3.1 fails already at level one, and the
last counting argument has independent errors. The useful observation
is that each block of six exponents offers **two** choices. Ranking
the choices gives an elementary repair at a prescribed level. Keeping
the two choices and weighting residues gives a short certificate for
many paths with bounded exponents. For the landing problem the stronger
historical estimates also give a uniform bound in terms of the ratio
of the height cutoff to the target, as explained below.

## The inverse equation and the exact level

Write $U$ for Liu's Syracuse map on positive odd integers, reserving
$S$ for our section. Thus $U(n)=(3n+1)/2^{v_2(3n+1)}$.
Liu counts **odd** starts up to $X$ whose orbit reaches 1. Level is
the first hitting time under $U$. An odd unit here means an odd
positive integer prime to 3.

Read the exponents backwards from the target. For $a_0=1$ and
$v_j\ge1$ put

$$
 a_j=\frac{2^{v_j}a_{j-1}-1}{3},\qquad
 3^\ell a_\ell=2^{v_1+\cdots+v_\ell}
   -\sum_{j=0}^{\ell-1}3^j2^{v_{j+2}+\cdots+v_\ell}.
$$

The final numerator having exact 3-adic valuation $\ell$ is Liu's
primary congruence. It gives precisely the inverse paths through
odd units. Indeed, writing the numerator at length $j$ as $D_j$
gives $D_0=1$ and $D_j=2^{v_j}D_{j-1}-3^{j-1}$. If $3^j\mid D_j$,
then $3^{j-1}\mid D_{j-1}$ with quotient prime to 3. Work backwards
to get integrality, then forwards to get positivity and oddness.
Conversely the recurrence gives the congruence from any such path.
The restriction $v_1>2$ skips the inverse loop at 1. No later $a_j$
can equal 1 since $U(1)=1$. Thus the level is exact and the forward
valuations recover the tuple. This proves the intended correspondence
of Lemmas 2.3–2.4, with the shortened tuple at level $\ell-1$.

For a current odd unit $a$, a positive exponent $v$ works exactly when
$2^v a\equiv4,7\pmod9$. The order of 2 modulo 9 is six. The table
therefore repeats after adding 6 to each exponent.

| $a\bmod9$ | 1 | 2 | 4 | 5 | 7 | 8 |
|---|---|---|---|---|---|---|
| Allowed $v$ in $[1,6]$ | 2, 4 | 1, 3 | 2, 6 | 3, 5 | 4, 6 | 1, 5 |

## Where v2 fails

* **Lemma 3.1.** Take $\ell=1$, $u_1=2$. Both $v_1=8$ and $10$
  satisfy $\lfloor(v_1+1)/6\rfloor=1$ and both solve the primary
  congruence. The starts are 85 and 341. Both reach 1 in one
  Syracuse step. More generally every full six-integer block in
  the lemma contains two admissible exponents. In the induction on
  p. 5 the proposed digit $w_\ell$ cannot be chosen as printed.
  The condition $2^{r_\ell}\equiv a\pmod3$ already implies
  $4^w2^{r_\ell}a\equiv1\pmod3$ for every $w$.
* **Lemma 4.4.** The partition argument admits tuples without
  Lemma 3.1's coprimality condition. Also its displayed size estimate
  would give $B\le4^6/192=64/3$ for the preceding example. Even the
  smaller of the two actual starts exceeds that. Selecting one of
  the admissible digits does not repair this inequality.
* **The last count.** Put $L=\log_4 X$. With the paper's
  $\ell=\lfloor L/(3+\log_4 3)\rfloor$, the displayed
  $\omega(L/3,\ell)$ cannot dominate $\binom n\ell$ for the
  stated $n=\lfloor L/3+\ell(1+(\log_4 3)/3)\rfloor$.
  Even allowing all positive parts gives only
  $\binom{\lfloor L/3\rfloor}{\ell}$. If every part must be at
  least two, the count is zero for large $X$. Independently,
  Lemma 4.1 misses a term. For $\ell/n$ bounded away from 0 and 1,
  Stirling gives
  $\log_2\binom n\ell=nH_2(\ell/n)-\tfrac12\log_2 n+O(1)$.
  Even the indicated binomial coefficient alone would lose a factor
  of order $\sqrt{\log X}$ against the stated leading power.

There is a simple distinction concerning Definition 4.3. If parts
start at two, Lemma 4.4's **inequality** can be recovered separately.
For each $u_j\ge2$ use the block $6(u_j-2)+[1,6]$, taking digit 4
at the root and the smaller allowed digit thereafter. Then
$v_j\le6(u_j-1)$, the blocks recover the parts, and the stated
size bound follows. If parts start at one, $X=1,\ell=2$ already
contradicts the inequality, since $(1,1)$ is counted and 1 has
level less than two.

## A direct repair at one level

Start with the inverse step $1\leftarrow5$ of exponent 4. At each
of $t$ further steps prescribe a free positive rank $u_j$ and take
the $u_j$-th admissible exponent in increasing order. The table
implies $v\le3u_j+1$. Indeed the first two exponents are at most
4 and 6 and the next pair adds six. If $\sum u_j\le2t$, every
resulting number is at most $5(2^7/3)^t$. Distinct rank tuples
give distinct starts by the exact level argument. There are
$\binom{2t}{t}$ tuples, by choosing their strictly increasing
partial sums in $[1,2t]$.

Take $t=\lfloor\log_{128/3}(X/5)\rfloor$ for $X\ge5$. With
$\pi(X,\ell)$ as in Liu, this proves

$$
 \pi(X,t+1)\ge\binom{2t}{t}
 \gg\frac{X^{2/(7-\log_2 3)}}{\sqrt{\log X}}.
$$

The exponent is about $0.369342$. Liu's target is
$H_2(1/(2+\tfrac23\log_4 3))/3\simeq0.3227564$, where
$H_2$ is binary entropy. In fact that target is at most $1/3$,
so the repaired estimate proves the full stated lower bound
without relying on decimal rounding.

## A small certificate with bounded exponents

Here is a second use of the table, in the spirit of the
[Krasikov–Lagarias inequalities](https://arxiv.org/pdf/math/0205002).
Fix **any** odd unit $a$. We count odd units up to $X$ reaching
$a$ along a path of $U$ with all exponents at most $V$ and all
odd values at most $X$. Put $D=64/3$ and $R=2^V/3$. For
$X\ge DRa$ the count is at least

$$
 \frac{\min w}{\max w}\left(\frac{X}{DRa}\right)^\beta
$$

for either row of this table. Weights are indexed by residues
$1,2,4,5,7,8$ modulo 9 in this order.

| $V$ | $\beta$ | Weights $w$ | Integer lower bounds $d_v$ in order $v=1,\ldots,V$ |
|---:|---:|---|---|
| 6 | $1/2$ | 4, 6, 3, 3, 2, 4 | 1224, 866, 612, 433, 306, 216 |
| 12 | $3/5$ | 9, 14, 6, 6, 4, 10 | 1275, 841, 555, 366, 241, 159, 105, 69, 45, 30, 19, 13 |

**Verification.** Write $\beta=p/q$. Check
$d_v^q 2^{pv}<1000^q3^p$ and, for each unit $z$ modulo 27, form

$$
 \sum_{\substack{1\le v\le V\\2^v z\bmod9\in\{4,7\}}}
 d_v w\left(\frac{2^v z-1}{3}\right)-1000w(z).
$$

The minima over the three lifts of each residue modulo 9 are
$(330,120,246,60,162,590)$ and $(289,85,742,113,38,222)$.
These are small integer checks. The child residue only needs
$z\bmod27$. Thus replacing $z$ by all the indicated children
increases the total weight $w(z)z^{-\beta}$, since each child is
less than $2^v z/3$.

**Proof of the count.** Of the two children of $a$ from the first
block, at least one $b$ is nonperiodic. Any periodic child would
lie on the cycle containing $a$, with a unique predecessor on that
cycle. Choose such a nonperiodic $b$, so $b<Da$. Its inverse tree
has no repeated value. Two paths of different lengths to $b$
from the same value would make $b$ periodic, and a given forward
path fixes all its valuations. Expand every node $z\le X/R$
using all admissible exponents through $V$, stopping at its first
crossing above $X/R$ on each branch. Every node is at most $X$.
Distinctness makes the tree finite even though some inverse steps
decrease. Its leaves carry at least the weight of $b$, and each
carries at most $(\max w)(X/R)^{-\beta}$. This proves the bound.
The choice of a nonperiodic seed is also used in
[Mazur's fixed-target argument](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf).

## Historical comparison and a consequence for landings

[Krasikov and Lagarias, Theorem 6.1](https://arxiv.org/pdf/math/0205002#page=16)
count **all** positive starts reaching a fixed target prime to 3.
Their bound is $X^{0.84}$ for sufficiently large $X$. Their proof
reports a feasible linear program with $\lambda=1.7922310$,
giving $\gamma=\log_2\lambda\simeq0.8417566$. We rely on their
reported feasibility here. The elementary estimates above are
independent of it.

There is only a constant cost to require odd units for target 1.
Write a converging input as $2^t r$ with $r$ odd. If $3\mid r$,
replace it by $2^t(4r+1)$, using $T(4r+1)=4T(r)$ for the shortcut
map. This gives a converging unit $m$ at most five times the
original input and the map is at most two-to-one. Pick
$1\le v\le6$ with $2^v m\equiv4\pmod9$. Then $(2^v m-1)/3$ is
a converging odd unit and determines $m$ up to six choices.
Thus one gets $\gg X^{0.84}$ odd starts directly. The extra slack
in $\gamma$ absorbs the constant for the literal $X^{0.84}$
inequality. The same transfer gives $\gg X$ odd starts under
[Mazur's 2026 preprint, Theorem 1.1](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf).
This last assertion depends on that external result.

**Uniform height bound for the section.** For $y\in S$ and
$H\ge20\cdot2^{17}y$, at least

$$
 c\,(H/y)^{0.84}
$$

distinct starts in $S$ reach $y$ under $T$ with all intervening
shortcut values at most $H$, for an absolute $c>0$ under the same
Krasikov–Lagarias input. This uses their
[Section 2, Theorem 2.2](https://arxiv.org/pdf/math/0205002#page=3).
Their $\varphi_k^m(t)$ is an infimum over **nonperiodic** targets
$b$ in the indicated class, counting paths to $b$ that stay below
or at $2^t b$. For $k=11$, $m\equiv2\pmod3$, and $t\ge0$, the
bound is a positive constant times $\lambda^t$, uniformly by
taking the minimum over finitely many classes.

For our $y$, choose $b$ from $4y$ and $2(2y-1)/3$. Both are 2
modulo 3 because $y\equiv2\pmod9$. Both reach $y$ in two steps.
At most one is periodic, as their intermediate values have opposite
parity. Choose a nonperiodic one. Set $X=H/(5\cdot2^{17})\ge4y$
and $t=\log_2(X/b)$. The quoted estimate gives
$\gg(X/b)^\gamma$ starts whose paths to $b$ stay at most $X$.
Use the same replacement of multiples of three as above. Their
initial halvings cannot have reached the unit $b$, so the
replacement still reaches $b$ and all values are at most $5X$.
Multiply each resulting unit by a power of two of exponent at most
17 to enter $S$, using the order of 2 modulo 27. At most 36 original
starts yield the same point of $S$. The added halvings and the final
two steps from $b$ all stay below or at $H$. Since $b\le4y$, this
gives the asserted uniform bound.

In [landing coordinates](../landing-dynamics-2026-12-12/README.md)
these are actual predecessors of the index of $y$. The height
allowance is a large multiple of $y$. The estimate leaves open the
strictly smaller source needed for a descent argument.
