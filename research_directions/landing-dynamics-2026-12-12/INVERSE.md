# How many inputs have the same landing point?

Let $T$ be the shortcut map and $S=20+27\mathbb Z_{\ge0}$. Write $L(x)$ for
the first visit to $S\cup\{1\}$ at **positive** shortcut time, even when
$x$ itself belongs to $S$. The following results concern ordinary positive
integers. They use neither a conjecture about convergence nor a bound on
cycle length.

## 1. The terminal fibre is explicit

**Theorem.** Among inputs in $S$, exactly $20$ and $128$ land at one.
On all positive inputs the full fibre is

$$
L^{-1}(1)=\{1,2,4,8,16,32,64,128,5,10,20\}
\ \cup\ \{3\cdot2^j,21\cdot2^j:j\ge0\}.
$$

**Proof.** The only reverse steps from $v$ are $E(v)=2v$ and
$O(v)=(2v-1)/3$, the latter available precisely when $v\equiv2\bmod3$.
In tracing a path backwards, each point after a step is a possible
input. At any further visit to $S\cup\{1\}$ the path must end, since
going farther would leave a forbidden intermediate visit.

Doubling one gives $2,4,8,16,32,64,128$, stopping at $128\in S$.
Odd predecessors along this path occur at $2,8,32$, giving respectively
$1,5,21$. The first stops. From $5$ one may double to $10$ and then
$20$, or take the odd predecessor $3$. At $3$ and $21$ and all their
doubles, only doubling is possible. This exhausts the tree. $\square$

In particular, convergence on $S$ is equivalent to every member of $S$
eventually reaching one of $20,128$ by zero or more returns. The two
possible last visits do not put a bound on the number of earlier ones.

## 2. Every target in S has infinitely many S predecessors

**Theorem.** Fix $y\in S$. For every integer $k\ge0$ there exists $x\in S$
with $L(x)=y$ and exactly $k$ odd inputs in that first-return path.
One may take

$$
x\le 2^{18}(256/3)^k y.
$$

**Proof.** Index the units modulo 27 by $r_i=20\cdot2^i\bmod27$.
The full list, starting at index 0, is

$$
20,13,26,25,23,19,11,22,17,7,14,1,2,4,8,16,5,10.
$$

It has period 18. Reverse doubling advances the index by one. A path
backwards from $y$ cannot encounter $1$ or $2$, since their forward
cycle misses $S$. Thus we need only avoid index 0 until the final
step. With no odd inputs, the unique predecessor in $S$ is $2^{18}y$.

For the general construction start at $y$ with index $i=0$. At the
start of each round $i\le11$. Double to index 12, obtaining a value
$u\equiv2\bmod27$. Use the following rule.

| $u\bmod81$ | Next value | Its residue modulo 27 | New index |
|---:|---|---:|---:|
| 2 | $O(u)$ | 1 | 11 |
| 29 | $O(u)$ | 19 | 5 |
| 56 | $O(4u)$ | 14 | 10 |

The last row uses two more doublings through indices 13 and 14.
All three choices give positive integral predecessors and restore
the index condition. Repeat $k$ times, then double to index 18.
The reversed path is an actual first return in forward time.

For a round that inverts at index $j$ and ends at index $i'$, the
length is $j-i+1=(i'-i)+(j+1-i')$. The last summand is respectively
$2,8,5$. Including the final doublings, the total length is at most
$18+8k$. The forward affine numerator is $3^k x+B$, $B\ge0$, which
gives the bound. Different $k$ give different inputs by uniqueness of
the first-return path. $\square$

Thus $L:S\to S\cup\{1\}$ is onto. In particular no target residue
class inside $S$ can be discarded merely because it lacks predecessors.
For $X\ge 2^{18}y$ the number of distinct predecessors at most $X$
is at least $1+\lfloor\log_{256/3}(X/(2^{18}y))\rfloor$.

## 3. Finite enumeration and an exact average

Let $a_k(y)$ count the preceding $S$ inputs with exactly $k$ odd
steps. Reverse paths between units never pass through multiples of
three, since any reverse path from a multiple of three can only double.
From a node at index $i$, the next odd inversion is possible after
$j-i$ doublings precisely for

$$
j\in\{0,2,6,8,12,14\},\qquad j\ge i.
$$

Indeed $r_j$ must be 2 modulo 3 and must differ from 5 modulo 9 to
keep the predecessor a unit. Index 0 is allowed only at the initial
target. After each odd inversion, one can finish in exactly one way
using only doublings, stopping immediately if the index has become 0.
To extend the path with another odd inversion one must still be outside
$S$. This gives a finite complete enumeration for each $k$.

In particular $a_0=1$ and $a_1=6$. Here are the indices after one odd
inversion, in order of increasing $j$, and the resulting second counts.

| $y\bmod81$ | $j=0$ | 2 | 6 | 8 | 12 | 14 | $a_2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 | 1 | 2 | 15 | 6 | 5 | 4 | 22 |
| 47 | 13 | 8 | 9 | 12 | 17 | 10 | 10 |
| 74 | 7 | 14 | 3 | 0 | 11 | 16 | 10 |

**Theorem.** For $k\ge1$, $a_k(y)$ depends only on $y\bmod 3^{k+2}$.
The average over the $3^{k-1}$ lifts of $20\bmod27$ is

$$
\overline a_k=\frac{18}{5}\left(2^k-3^{-k}\right).
$$

**Proof.** To decide if the $k$th inversion is available needs the index
just before it. The previous $k-1$ odd inversions remove one ternary
digit each, while doublings preserve precision. No extra digit is needed
to decide the final index for the purpose of counting, since there is
always exactly one even completion.

For the mean, group noninitial indices into five types $A,B,C,D,F$,
respectively $1$–$2$, $3$–$6$, $7$–$8$, $9$–$12$, $13$–$14$.
Indices $0,15,16,17$ cannot extend. Within each type the permitted
$j$ are the same. Given previous index choices, the next unused ternary
digit is uniform under the finite averaging above. For each fixed $j$,
the output index therefore has three equiprobable values as follows.

| $j$ | Possible output indices |
|---:|---|
| 0 | 1, 7, 13 |
| 2 | 2, 8, 14 |
| 6 | 3, 9, 15 |
| 8 | 0, 6, 12 |
| 12 | 5, 11, 17 |
| 14 | 4, 10, 16 |

To verify uniformity, for a fixed path through $l$ odd inversions the
current value is $(2^d y-C')/3^l$, where $d$ is its length. Changing
$y$ by $3^{l+3}$ changes this value by $27\cdot2^d$. Thus the three
next lifts exhaust the three possible digits and this holds after
each further prescribed choice. No independence of sibling paths is
assumed.

Let $A_k,\ldots,F_k$ denote the mean numbers of completions with $k$
more odd inversions from the indicated types. The first counts are
$(5,4,3,2,1)$. For $k\ge2$ the table gives, with unindexed letters
standing for the counts at $k-1$,

$$
\begin{aligned}
3(A_k,B_k,C_k,D_k,F_k)
&=\big(A+C+F+4(B+D),\ 4(B+D),\\
&\qquad 3(B+D),\ 2(B+D),\ B+D\big),\\
3\overline a_k&=2(A+C+F)+4(B+D).
\end{aligned}
$$

Consequently $(B_k,C_k,D_k,F_k)=(4,3,2,1)2^{k-1}$ and
$A_k=(28/5)2^{k-1}-(3/5)3^{1-k}$. Substituting into the root
equation gives the claimed mean, also valid at $k=1$. $\square$

## 4. Infinite fibres are sparse

Fix $m\ge1$ and a positive target $a$. In any $M\ge2$ consecutive
terms of $S$, the number with $L^m(x)=a$ is at most

$$
O_m\left((1+\log M)^{m-1}M^{\log_2\lambda}\right),
\qquad \log_2\lambda\simeq0.635813.
$$

Here $\lambda$ is the reciprocal of the positive root of
$z^2+z^3+z^4+z^5+z^8+z^{11}=1$. The implied constant is uniform in $a$.

**Proof.** By the [avoidance count](LAW.md), the number of length-$t$
words from residue 20 with no further visit to 20 modulo 27 is
$O(\lambda^t)$. A word with at most $m-1$ such additional visits
splits into at most $m$ avoiding segments separated by the single
letters that complete visits. Counting the possible segment lengths
therefore gives $O_m((1+t)^{m-1}\lambda^t)$ words.

Put $N=\lfloor\log_2 M\rfloor$. If the $m$th landing occurs at or
before $N$ shortcut steps, truncate just before its last letter.
There were at most $m-1$ visits to $S$ by then. For each word including
the last letter, at most one input reaches $a$ by that word, since the
affine slope is positive. Summing the preceding bound through $N$ gives
$O_m((1+N)^{m-1}\lambda^N)$ by a geometric series. If the $m$th landing
is later, the first $N$ letters already satisfy the same visit bound.
Each parity word fixes one class modulo $2^N$, giving at most two
inputs in our interval of progression parameters because 27 is odd.
This proves the claim, including paths whose landings have already
reached the absorbing point 1. $\square$

The [finite checks](check_inverse.py) test the constructive paths,
small fibres and the mean formula. The uniform statements follow from
the proofs above.
