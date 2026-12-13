# Large growth on the index map itself

Let $S=20+27\mathbb N_0$ and $L(x)$ be the next positive-time
visit to $S$ or 1. Use $F(i)=\lfloor L(27i+20)/27\rfloor$.
Set $\kappa=\log_2 3$ and $n=\lfloor\log_2(K+5)/20\rfloor$.

**Theorem.** For almost every bit length $K$ of the **index**, at
least $2^{\lfloor n/16\rfloor-19}$ distinct $K$-bit starts $i$ have

$$
 F^n(i)>2i^\kappa\max\{(81/32)^n,(\log_2 i)^{1/15}\}.
$$

The outputs are distinct. Every step on these chains increases the
index. Each index is **the least immediate predecessor** of the
next one, among all nonnegative indices. For $x=27i+20$ the original
shortcut time is $t=K+5+5n$, with

$$
 T^t(x)=L^n(x)>x^\kappa\max\{(81/32)^n,(\log_2 x)^{1/15}\}.
$$

There are $O(X^{319/320})$ exceptional $K<X$.
A second family at $t=K+5+3n$ gives at least
$2^{2n+\lfloor n/16\rfloor-19}$ starts. Replace $81/32$ by $9/8$,
$1/15$ by $1/120$ and $319/320$ by $287/320$ in the conclusions.

These are [Lean theorems](../../lean-mathlib/CollatzAnalysis/IndexGains.lean)
with no external hypotheses. See `index_records` for a statement directly
about $F$, `large_indices` for the joint assertion, `many_landings`
for the second family and `Typical.shift` and `PowerSaving.shift` for
translation by five bits. No minimum over all $n$-jump histories is
claimed. The [greedy examples](GREEDY.md) show why that qualification
matters.

## 1. Selecting the initial class without assuming equidistribution

Here is a version of the [shared prefix theorem](HASH.md) for any
odd modulus $G$. Take $D=2^\ell$, $B=2^P$, $\ell\ge1$, $P\ge2$,
$Q=DB$, and assume $8G\le B$. Use $N>0$ suffixes of length $\ell$
with equal fall counts, preceded by $1^m01^{P-1}$.
In every period of $Q/4$ consecutive nonnegative $m$, except for
a fraction at most $8GB/N$, the following holds **simultaneously**
for every $r<G$. There are at least $N/(2B)$ distinct starts $x$
in class $r\bmod G$ for those words, with

$$
 5G\,2^{m+\ell}\le x<8G\,2^{m+\ell}.
$$

In particular $\lfloor x/G\rfloor$ has $m+\ell+3$ bits.
When $G=27$, $x$ has exactly $k=m+\ell+8$ bits.

**Proof.** Each root $R$ satisfies $R\equiv-1\bmod B$.
Fix $j$ in $[0,G)$. Use the multiplier

$$
 a' = G^{-1}(3^{-m}+(3G+j)D)\pmod Q.
$$

It is odd and, for fixed $j$, takes distinct values throughout
the period. A hit $v=a'R\bmod Q$ in $(2D,4D)$ gives

$$
 z=Gv+(3G+j)D \equiv 3^{-m}R \pmod Q,
 \quad 5GD<z<8GD\le Q.
$$

Thus $x=2^m z-1$ realizes the word. We have
$x+1\equiv2^{m+\ell}j\bmod G$. The $G$ values of $j$ cover
the classes. Charge the exceptional set once for each $j$.
This is the entire price of simultaneous success. See
[Progressions](../../lean-mathlib/CollatzAnalysis/Progressions.lean)
and [Residues](../../lean-mathlib/CollatzAnalysis/Residues.lean).
The proof works at finite precision even if $G$ varies.

## 2. Arranging exact first returns

Use $G=27$ and class 20. For the first family choose $q=2,s=5$,
for the second $q=4,s=3$. In both cases put $k=K+5$ and
$$
 P=sn+8,\quad \ell=(20-s)n-6,\quad m=k-\ell-8 .
$$
Use $u=13n+2q-8$ slots of which $n-2$ carry $01^q$ and the
rest carry $1$. Append $01$. This makes the required length
$\ell$, and with the prefix there are $n$ falls in $k+sn$ steps.

Starting from $S$, the first rise brings us to 17 modulo 27.
Further rises give 26. Halving at 17 or 26 gives 22 or 13.
The following rise returns to 20. There is at least one rise
before each such pair $01$ in its own jump, and no intermediate
stop. The last fall has just **one** rise after it. This is
important. We are measuring the endpoint at the actual landing.
The last peak is two steps earlier and is a strict record.
Each completed return increases the value even when the endpoint
is below that last peak.

By [the one-fall comparison](GREEDY.md), each previous section member
is the least source of its successor. This also holds for indices
because all outputs have positive index, so merging 1 with 20
in the definition of $F$ causes no ambiguity. Two such paths
meeting after the same number of returns must agree back to their
starts. [CleanWords](../../lean/Collatz/CleanWords.lean) checks
these statements and their restriction to subchains.

## 3. Counting and growth

For $n\ge960$ the earlier binomial certificate gives
$2^{5n+\lfloor n/16\rfloor}\le\binom{13n}n$.
Removing a slot while reducing the number of chosen positions
costs at most a factor 16 here. Removing an unchosen slot costs
at most two. Do each twice. Hence
$2^{5n+\lfloor n/16\rfloor}\le2^{10}\binom{u}{n-2}$.
The period is $2^{20n}$. Write $D'=(5-s)n+\lfloor n/16\rfloor$.
Our multiplicity is at least $2^{D'-19}$ and the exceptional
fraction in each period is at most $2^{26-D'}$.
See [Returning](../../lean-mathlib/CollatzAnalysis/Returning.lean).
The [same summation over bit lengths](DENSITY.md) proves the stated
powers for the exceptional sets, unchanged by a fixed translation.

The original growth estimate follows from the product lower bound.
Write $y=27j+20=L^n(x)$. Since $y>x$, we have $j\ge1$ and $y\le47j$.
Also $27^\kappa>128$. Thus $y>x^\kappa A$ implies
$47j>128i^\kappa A$ for $A>0$, which more than suffices.
In the logarithmic factor use $i\le x$.

## 4. What this says about the strategy

The [fixed-visit obstruction](BOUNDED.md) does not control increasing
depth. This construction reaches an unbounded number of visits,
with explicit growth on both clocks. It uses only locally minimal
predecessors. That local test alone cannot remove the family. The
number of jumps grows only as $\log\log i$, which is still too
small to give a fixed extra exponent in this construction.
For related work see [the comparison of excursion questions](LITERATURE.md),
[the hashing references](HASH.md) and
[the comparison of inverse tests](../inverse-competition-2026-12-13/LEAST_GROWTH.md).
The balance-record map in the latter reference samples at different
times from $L$. We do not transfer a minimizing property between
these clocks without a separate argument.

The [comparison at equal balance](SECOND.md) gives such a separate
argument for these starts at every shortcut prefix, with the
same counts. It also identifies the second and third sources.
