# 9. Ramzy's dyadic intervals and two ways to certify a start

Abdelrahman Ramzy, [*Note on Collatz conjecture*](https://arxiv.org/abs/2310.13930v1),
21 October 2023. References to equations and tables use the
[ten-page v1](https://arxiv.org/pdf/2310.13930v1).

**Assessment.** Earlier density results imply the headline conclusion,
as Ramzy acknowledges. The distinctive part is a lower bound for the
number of odd starts that fail every coefficient test in the paper
but have an odd one-step predecessor in the verified interval.
Ramzy returned to Conjecture 3.1 in 2026. Here we give a short proof
using the same gap as in his paper or the one in our report, simplify both counting formulas and
justify the predecessor construction. We could reproduce
the columns $\gamma(n)$ and $\delta(n)$, but the incidental counts
conflict with the paper's own example.

The last section gives a project deduction related to Conjecture 5.3.
For a precise reading of the incidental count, it and $\delta(n)$
are within constant factors of each other. In fact we can quantify
the overlap and the exceptions to both tests even **inside the
landing class** $20\bmod27$.

## What follows from earlier work

Put $M=2^n$. Work in $(M,2M]$ and use $T(x)=x/2$ for even inputs,
$T(x)=(3x+1)/2$ for odd inputs. These are Ramzy's cells $B$ and $BA$.
Thus $C_n$ takes exactly $n$ shortcut steps. Write $o_j$ for the
number of odd inputs in the first $j$ steps.

* [Terras (1976), Theorem 1.2 and Corollaries 1.3–1.4](https://www.impan.pl/shop/publication/transaction/download/product/101028?download.pdf)
  give the parity coding behind §2. Every binary word of length $j$
  occurs on exactly one residue class modulo $2^j$. Adding $2^j$ to
  a start preserves the word and adds $3^{o_j}$ to the endpoint,
  flipping its parity. This proves the assertion by lifting one bit
  at a time. In $(M,2M]$ the odd starts therefore realize exactly
  once each length-$n$ word beginning with 1.
* Allouche (1978–79) and Korec (1994) already imply that all but
  $o(M)$ starts here reach a value below $M$. See
  [Tao, §1.1, p. 2](https://arxiv.org/pdf/1909.03562v7#page=2)
  and [Lagarias, entry 103](https://arxiv.org/pdf/math/0309224v13).
  Fix $\log_4 3<b<1$. Korec gives a value below $x^b$ for a set
  of starts of natural density one. The exceptions through $2M$
  number $o(M)$, and $(2M)^b<M$ eventually. Natural density is
  important here. A set of logarithmic density zero could contain
  the whole interval for a sparse sequence of $n$.

Assuming convergence through $M$ then gives convergence for all these
successful starts. Even one exception prevents iterating this inference
as a proof by induction. Ramzy's finite tests have the advantage of
specifying a deadline or an explicit smaller source.

In fact [Inselmann, Theorem 1.1](https://arxiv.org/pdf/2402.03276v3#page=2)
gives $T^n(x)\le(\sqrt3/2)^n x^{1+\varepsilon}<M$ on a set of
relative density tending to one in this interval. Take
$0<\varepsilon<1-\log_2\sqrt3$. The allowed time range includes $n$
since $x>M$. This gives descent even at the specified shortcut time.

## The half-size coefficient test

**Later work by Ramzy.** In his [June 2026 collection](https://doi.org/10.5281/zenodo.20811787)
the first paper, Theorem 3.2, uses finite verification through
$n=100000$. The [second paper, Theorem 9.3 and §§9–10, pp. 53–57](https://zenodo.org/records/20811787/files/Preprint%20on%20Collatz.pdf#page=53),
covers every $n$. Its proof takes the **first** prefix meeting the
test and bounds the additive remainder there, invoking a power gap
attributed to Ellison. Its conclusion is that the orbit falls below
$M$. The following argument covers **every** successful prefix, even
for even starts. Both arguments depend on an external power gap.
The 2026 discussion of starts reached from below (§§11–13) uses
different counting conventions, including even starts in the enlarged
$\gamma$. We discuss the 2023 tables and Conjecture 5.3 in their own
notation below.

Call a prefix of length $j$ successful when
$3^{o_j}<2^{j-1}$, Ramzy's (3.1). The factor of two allows for
the full width of the interval. For every $j\le n$ the following
strong form of Conjecture 3.1 holds.

$$
3^{o_j}<2^{j-1}\quad\Longrightarrow\quad T^j(x)<M
\quad\text{for every }x\in(M,2M]\text{ realizing the prefix}.
$$

Indeed, put $a=o_j$. The [affine offset estimate](05-paradoxes.md)
gives $2^jT^j(x)=3^a x+B$ with $0\le B\le2^{j-a}(3^a-2^a)$.
The upper bound places all the ones last. Each exchange of 10 for
01 increases the offset. Write $\Delta=2^{j-1}-3^a>0$. Then

$$
2^j(T^j(x)-M)\le -2M\Delta+2^{j-a}(3^a-2^a).
$$

For $a=0,1$ the integer gap $\Delta\ge1$ suffices. For $a\ge2$ use
$\Delta>(3/2)^a$ from the [report's proof of “Short cofactor inverse
words”](../../research_report/sections/arithmetic_approximation.tex).
As $2^j\le M$, the right side is strictly negative.

In fact this last comparison also follows from the same external input
as in Ramzy's follow-up. Let $u=j-1$. For $u\ge28$,
[Ellison (1971), Theorem 3, p. 12-05](https://www.numdam.org/item/STNB_1970-1971____A10_0.pdf#page=6)
gives
$$
 \Delta>2^u e^{-u/10}>(3/2)^u>(3/2)^a.
$$
Here $a<u$ by success and the largest exceptional exponent in
Ellison's list is 27. For $u<28$ the small powers below suffice.

For the alternative proof via the report, at each $2\le a<128$ take the least $u$ with
$2^u>3^a$ and check $2^a(2^u-3^a)>3^a$ by integer arithmetic.
For $a\ge128$, a failure at that $u\le2a$ would imply

$$
(2a)^{-14}<u\ln2-a\ln3\le\ln(1+2^{-a})<2^{-a},
$$

impossible since $2^a>(2a)^{14}$ from 128 onward. The lower bound
uses Rhin's theorem as stated in
[Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf),
with the report's qualification that the original proof was
inaccessible. Either estimate suffices at the exact boundary.
For the density assertion alone, any fixed $1/2<p<\log_3 2$ suffices.
The same offset estimate gives $T^n(x)\le 2\cdot3^{pn}+(3/2)^{pn}<M$
eventually if $o_n\le pn$. Only a vanishing binomial tail remains.

## Counting the words

Call an odd start **remaining** if none of its first $n$ prefixes
succeeds. Write $\rho=\log_3 2$, $d_j=\lfloor(j-1)\rho\rfloor$.
A remaining word satisfies $o_j>(j-1)\rho$ at every $j$, including
$j=1$ by oddness. Let $F_j(a)$ count such words of length $j$ with
$a$ ones. Initialize $F_1(1)=1$, with all unspecified entries zero.
Appending a bit gives

$$
F_j(a)=\mathbf1_{a>d_j}\big(F_{j-1}(a)+F_{j-1}(a-1)\big)
\qquad(j\ge2).
$$

Thus $R_n=\sum_a F_n(a)$ counts remaining odd starts, and
$\gamma(n)=2^{n-1}-R_n$ counts Ramzy's official and non-official
chains together. This proves Lemma 3.7 since $R_{n+1}\le2R_n$.
Monotonicity alone would leave the limiting fraction undetermined.

Here is why this agrees with the much longer (3.5). The words with
$o_n\le d_n$ give (3.2). For a word ending with $y>d_n$ ones in total
that had a successful prefix, cut after the **last** such prefix.
If it contains $u$ zeros, it contains exactly
$b_u=\lfloor(u-1)/(\log_2 3-1)\rfloor$ ones. Indeed success means
$f(\log_2 3-1)<u-1$ for its number $f$ of ones. The next bit is a
one and breaks the inequality. There are $\binom{u+b_u-1}{b_u-1}$
prefixes, with $2\le u\le n-y$. Before the $s$th subsequent zero
the total number of ones must be at least $b_{u+s}+1$. Recording the
number of ones still to come, plus one, gives a weakly decreasing
list of positive integers with respective upper bounds
$y-b_{u+s}$. These are exactly the bounds $w(s)$ in (3.5), with
$x=n-u$ there. Reading the list backwards gives the nested sums.
The empty list contributes one. The last successful prefix makes
this count disjoint.

## A smaller predecessor even when the test fails

An odd $x\in(M,2M]$ has a one-step predecessor $L\le M$ precisely when

$$
x\equiv2\pmod3,\qquad L=(2x-1)/3\le M.
$$

Then $L$ is odd, $L>2M/3$ and $T(L)=x$. The other possible one-step
predecessor $2x$ always exceeds $M$. If convergence has been verified
through $M$, this certifies $x$ at once. For instance $31\to47$ works
at $M=32$. Write $P_n$ for the number of remaining odd starts with
such an $L$. A longer comparison $T^t(L)=x$ with $t>1$ falls outside
this test.

Ramzy's $\delta(n)$ counts shorter words in a construction giving a
lower bound $\delta(n)\le P_n\le R_n$. For example $n=7$ gives
$\delta(7)=1$, $P_7=7$, $R_7=30$. Write
$r_K=n-2K-1$, $e_1=0$ and $e_K=1$ for $K\ge2$. Formula (5.5) becomes

$$
\delta(n)=
\sum_{K\ge1,\ r_K\ge1}
\ \sum_{a+e_K>d_n} F_{r_K}(a).
$$

Indeed, for $q=r_K-a$ zeros we need $q\le r_K+e_K-d_n-1$,
giving (5.3). For $n\ge7$ the last nonempty $K$ is
$\lfloor(n-d_n-1)/2\rfloor$, equivalent to (5.2). Before the
$s$th zero the number of ones must be at least $b_s+1$, with
$b_1=0$. The same reversed list as above has bounds $a-b_s$,
which simplify (5.4). The all-ones word supplies the separate
term for $q=0$.

**Why the lower bound works.** Ramzy's intervals are

$$
I_K=\left(\frac{2M}3+\frac{M}{3\cdot4^K},
           \frac{2M}3+\frac{M}{3\cdot4^{K-1}}\right].
$$

Each has length $2^{r_K+1}$. For each counted prefix of $x$ there
is exactly one $L\in I_K$ with parity word 1 followed by that prefix.
The initial 1 ensures $T(L)=x$. For $K=1$ the first $n-3$ bits already
contain more than $d_n$ ones, so every continuation remains eligible.

For $K\ge2$ the only doubtful case is $a=d_n$. Through position $n-3$
the word stays eligible even if all extra bits are zero, since
$d_n>\rho(n-4)$. A one anywhere after the prefix through position
$n-2$ then guarantees eligibility all the way to $n$. If the word
fails, those bits are all zero. Replace $L$ by $L+M/4\in I_1$.
This adds $3M/8$ to $x$, preserving its first $n-3$ bits and
flipping bit $n-2$ to one. The replacement works. It has exactly
$d_n$ ones through $n-3$, so the $K=1$ count omitted it. All
replacements are distinct by translation and all unchanged sources
outside $I_1$ are disjoint from them. This proves the injection.
The source itself also fails every prefix test through $n$ since
its word begins with 1 followed by the first $n-1$ bits of $x$.

## The incidental column needs a convention and a correction

Definition 3.6 mentions failure of (3.1) without explicitly excluding
successful shorter prefixes. To count *additional* hits beyond
$\gamma(n)$ as on p. 5, put

$$
J_n=\#\{x\text{ remaining}:\min_{1\le j\le n}T^j(x)\le M\}.
$$

This uses the target interval $[1,M]$. The strict version uses $<M$.
Ramzy's own example $9\to14\to7\to11$ on p. 4 contributes to both
versions at $n=3$, yet Table 1 and the table on p. 9 give zero.
At $n=6$ the starts $73,83,97$ give strict hits at $55,47,55$
respectively and none has a successful prefix. Again the table gives
zero. Counting only the final iterate would lose the stated example.

| $n$ | $\gamma(n)$ | $\delta(n)$ | Reported $T(n)$ | $J_n$ |
|---:|---:|---:|---:|---:|
| 3 | 1 | 0 | 0 | 1 |
| 6 | 17 | 0 | 0 | 3 |
| 10 | 354 | 8 | 31 | 38 |
| 14 | 6,565 | 64 | 257 | 413 |
| 20 | 455,200 | 6,949 | 18,125 | 24,806 |
| 25 | 15,415,312 | 83,390 | 272,512 | 379,018 |

The recurrence reproduces both formula columns through $n=25$.
For $J_n$ the [checker](check_followups.py) lifts only the words
still eligible at each prefix, then iterates their actual representatives
to test for a hit at any time through $n$. The word also determines
the location exactly. With $2^n T^n(x)=3^{o_n}x+B$, solve
$x\equiv-3^{-o_n}B\pmod M$ and take the unique representative in
$(M,2M]$. This answers the location concern after Definition 3.6.

The predecessor and incidental counts can overlap. For $n=10$,
$795\to1193\to1790\to895$ gives a hit below $1024$. The first seven
bits of $1193$ are 1011111, enough to include it in the $K=1$
construction since $d_{10}=5$. Adding both counts would double-count it.

## Four counts of the same order, even at landings

Put $\theta=H_2(\rho)\approx0.949955527$, where $H_2$ is binary entropy.
Among the remaining starts, ask two questions.

1. Does the start hit $[1,M]$ in its first $n$ steps?
2. Does it have an odd one-step predecessor in $[1,M]$?

**Each of the four answers occurs**
$\Theta(2^{\theta n}/n^{3/2})$ **times**, even restricting to starts
$x\equiv20\bmod27$. In both cases with a predecessor we can require
membership in the $K=1$ construction itself.

For the upper bound, prepend two ones to a remaining word. Every
nonempty prefix of the new word satisfies $o_j>\rho j$, since
$2-3\rho>0$. The project's [ballot estimate](../sparse-formalization-2026-12-12/VASILYEV.md#the-ballot-estimate)
therefore bounds $R_n$ by the stated order.

For the lower bounds prescribe $n-7$ parity bits. Every such word
occurs 32 times in **each** of the two intervals

$$
(5M/4,3M/2],\qquad (3M/2,7M/4].
$$

The representatives in each are spaced by $2^{n-7}$, so at least
one is $20\bmod27$. In the first interval its predecessor lies in
$I_1$. In the second its odd one-step predecessor exceeds $M$. Thus the
interval decides the second question.

For a negative answer to the first question use a word of length
$n-7$ with $q=\lceil\rho n\rceil$ ones and strictly positive
$o_j-\rho j$ at every nonempty prefix. Even seven additional zeros
leave the multiplier above one, so the trajectory stays above $x$.
For a positive answer prepend 1100 to such a word of length $n-11$
with the same $q$. The four initial multipliers are
$3/2,9/4,9/8,9/16$, all above $1/2$, yet
$T^4(x)=(9x+5)/16<M$ for large $n$. Every subsequent prescribed
prefix multiplies $9/16$ by a factor above one. Again the $q$ ones
suffice for the last seven steps. In both constructions there are
more than $d_n$ ones by step $n-3$, as required for $K=1$.

For either length $l=n-O(1)$ there are at least $\binom lq/l$
choices of the positive word. Rotate any word of that weight just
after its minimum prefix sum for the increments $b-\rho$ on bits
$b$. The total is positive and there are no ties. Every output has
at most $l$ preimages. Stirling's formula gives the required lower
bound, and different words give distinct starts.

In particular $J_n/\delta(n)$ stays bounded above and bounded away
from zero. Convergence to a constant, as suggested in Conjecture 5.3,
remains a separate question for this corrected count. The project
also needs to distinguish the allowed smaller sources. At a landing
$x=27k+20$ the odd predecessor is $18k+13$, always outside the
landing class. Verification through $M$ can use it directly. A
[comparison requiring a smaller start in the same class](../affine-coalescence-2026-12-12/BRIDGE.md)
still needs an additional argument.
