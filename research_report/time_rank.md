# When does a height occupy a given rank?

[Chapter 77](../lean/book/Chapter77.html) · [Guide](../guide/binary_transducers.md) ·
[Exact tables](../research_directions/binary-transducers-2026-12-16/time_rank.py)

Fix a horizon $k$ for the exact shortcut, with time zero included.
Order the $k+1$ values of each path **separately** from largest to
smallest. Rank zero is the peak. This concerns variation in the
time of a peak over many starts. $M(k,t)$ compares starts at one
time and asks which achieves the largest height.

## Time and rank can be exchanged

**Theorem 1.** Take one start $X\ge 2^k$ in each residue class
modulo $2^k$. Keep any chosen set of total rise counts among
the first $k$ steps. For $0\le i,j\le k$,
$$
 \#\{X:\text{rank at time }i=j\}
 =
 \#\{X:\text{rank at time }j=i\}.
$$
In particular the time of the peak and the number of heights
above the start have the same distribution. This includes every
aligned block $X=N2^k+x$ for $0\le x<2^k$, $N\ge1$ and every
progression $C+at$ for $0\le t<2^k$, $C\ge2^k$, $a$ odd.

On an aligned block, keeping exactly $h$ rises is equivalent to
selecting the **final height** in $[N3^h,(N+1)3^h)$. In fact
$T^k(X)=N3^h+T^k(x)$ where $0\le T^k(x)<3^h$. These bands are
disjoint. An individual final height need not be preserved.

At $k=5$ take $N=1$, with no restriction on the number of rises.
Rows are times and columns are ranks.

| Time | 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 12 | 6 | 3 | 4 | 3 | 4 |
| 1 | 6 | 9 | 5 | 4 | 5 | 3 |
| 2 | 3 | 5 | 9 | 7 | 4 | 4 |
| 3 | 4 | 4 | 7 | 9 | 5 | 3 |
| 4 | 3 | 5 | 4 | 5 | 9 | 6 |
| 5 | 4 | 3 | 4 | 3 | 6 | 12 |

For example seven starts have rank 3 at time 2. One of them is
54 with orbit $54,27,41,62,31,47$. It pairs with 57 and orbit
$57,86,43,65,98,49$, with rank 2 at time 3. For every positive
$N$ the same pairing takes $32N+22$ to $32N+25$.

## Why the integer heights have this order

**Theorem 2.** For $0\le i<j\le k$ and $X\ge2^k$, let
$h_t$ count the rises through time $t$. Then
$$
 T^i(X)<T^j(X)\quad\Longleftrightarrow\quad
      2^{j-i}<3^{h_j-h_i}.
$$
Reversing both inequalities gives the other comparison, with
no ties. Indeed $2^i T^i(X)\ge X\ge 2^k$ puts the new starting
point at least at $2^{j-i}$. Use the
[endpoint theorem](height_automata.md) for $j-i$ steps. Each
comparison therefore depends only on the parity word, which
depends only on $X\bmod 2^k$. This is why the high digits may vary
independently. The size condition matters. $T^8(7)>7$ despite
$3^5<2^8$.

The [small signed counter](survival_machines.md) generated for
the **full** horizon $k$ consequently gives the complete order.
Use descending score $p h_t-qt$ and break ties in favor of the
earlier index. Applying the strict score comparison to the
segment proves the rule. The shorter horizon that can suffice
for survival from the initial point need not suffice for this
question.

## A constructive pairing

**Proof of Theorem 1.** Call a word of $a$ steps with $b$ rises
positive if $3^b>2^a$, negative if $3^b<2^a$. Segment order is
controlled by these signs. Put a mark at the height at time $i$.
Write the preceding steps in their original order $L$ and the
following steps in reverse order $R$. Each list ends next to
the mark.

In each list put each letter into the positive or negative part
according to the sign of the suffix starting at that letter,
preserving order. Every nonempty suffix of the positive part is
itself positive. Likewise the negative part has negative suffixes.
Induct from the right. If the current total is positive, deleting
a part with nonpositive log multiplier leaves it positive. The
negative case is symmetric. To reconstruct the word, the sign
of the two remaining parts together tells us which part supplies
the first letter. This rule works for every pair satisfying the
suffix conditions and inverts the split.

With subscripts denoting these two parts,
$$
 i=|L_-|+|L_+|,\qquad
 j=|L_-|+|R_+|.
$$
An earlier height above the mark corresponds to a negative suffix
on the left. A later height above the mark corresponds to a
positive suffix on the right. Exchange **only** $L_+$ and $R_+$,
reconstruct the two lists, and reverse the second list to put it
back in time order. The mark now has time $j$ and rank $i$.
Applying the operation twice restores the original word. It
preserves the number of rises, even the two negative lists.
Each resulting word has one binary address, by the classical
parity correspondence. This is the required bijection.

For 54 at time 2 the parity word is $01101$, so $L=01$ and
$R=101$. Their positive parts are $1$ and $11$, their negative
parts are both $0$. After exchange the word is $10110$, whose
low input digits have value 25.

## Counting without constructing the starts

**Product rule.** Let $P_m$ and $D_m$ count respectively the
length-$m$ words all of whose nonempty prefixes are positive,
respectively negative. Reversal gives the same counts for suffixes.
Both counts at zero are one. For the peak at $i$ the preceding
word must have positive suffixes. The following word must have
negative prefixes. Thus the peak count and by symmetry the
count with $i$ heights above the start both equal $P_iD_{k-i}$.

For the [survivor table](continuation_counts.md) split instead at
the unique minimum. At incoming multiplier $2^i/3^m$, a newly
accepted word must hit equality at $i$ with exactly $m$ rises
there. The nonempty suffixes of the preceding word are negative.
All nonempty prefixes of the rest are positive. The increase
in the count is $D_{i,m}P_{k-i}$, with $D_{i,m}$ counting just
the negative words with $m$ rises. Both product rules and the
connection to the earlier count are now proved in Lean.

**Full matrix formula [NoLean].** Write $P_m(z),D_m(z)$ for the
corresponding polynomials giving weight $z$ to every rise. The
entry in row $i$ and column $j$ is
$$
 \sum_{a=\max(0,i+j-k)}^{\min(i,j)}
     D_a(z)P_{i-a}(z)P_{j-a}(z)D_{k-i-j+a}(z).
$$
Take $a=|L_-|$. The four factors are exactly the four independent
words in the pairing. The coefficient of $z^h$ counts paths
with $h$ rises. Reflection across the other diagonal follows by
exchanging the two negative parts, or by reversing the original
parities and complementing both time and rank within $0,\ldots,k$.
This says nothing about the joint distribution of all ranks being
invariant under arbitrary permutations.

Each polynomial table uses the Pascal recurrence, retaining
only entries of the indicated sign. At $z=1$ a single matrix
uses $O(k^3)$ integer operations. Alternatively evaluate at
$z=2^{k+1}$. Since every coefficient is at most $2^k$, the
digits in this base recover every rise count without carries.
This version uses integers of up to order $k^2$ bits.

**Computation [NoLean].** In a complete 64-step block, among
all $2^{64}$ starts, 5,297,473,374,743,547,912 have peak time
zero and 27,542,195,013,871,668 have peak time 64.
The mean peak time is about 6.816. The answer is for the
first 64 steps including the starting height. It is not a
statement about the all-time peak or convergence.

## Relation to random walks and proof status

Taking logarithms turns the coefficient word into a walk with
increments $\log(3/2)$ and $-\log 2$. At a fixed total rise count
the increments are exchangeable. Equality of the time of a
maximum in distribution with the count of positive sums is a
classical case of the [Sparre Andersen identity](https://doi.org/10.7146/math.scand.a-10407).
[Brandt, Theorem 1.1](https://doi.org/10.7146/math.scand.a-10640)
allows a symmetric conditioning event and more general levels.
The suffix split and its inverse are the Feller chains read
backwards. See [Pitman and Tang, §2 and Lemma 2.1](https://arxiv.org/abs/2007.13991),
which points to Feller, *An Introduction to Probability Theory
and Its Applications*, vol. II, XII.8, Lemma 3.
[Wendel](https://doi.org/10.1214/aoms/1177705676) studies ordered
partial sums, discussed by Pitman and Tang in §3.2.

Our use of this machinery is the two-sided exchange around an
arbitrary mark and the address-level bijection on actual integer
trajectories. We claim no priority for the underlying random-walk
symmetries. A random model for the parities of an individual
infinite trajectory would be a different matter. Here equidistribution
is exact on the specified finite blocks.

[StreamSign](../lean/Collatz/StreamSign.lean) through
[StreamExchange](../lean/Collatz/StreamExchange.lean) prove the
invertible construction. [StreamOrder](../lean/Collatz/StreamOrder.lean)
through [StreamStride](../lean/Collatz/StreamStride.lean) handle the
actual order, partner, symmetry and odd strides.
[StreamMinimumWord](../lean/Collatz/StreamMinimumWord.lean) through
[StreamCountWords](../lean/Collatz/StreamCountWords.lean) verify
both product rules and the identity with the earlier count.
The [Mathlib version](../lean-mathlib/CollatzAnalysis/StreamOrder.lean)
supplies the gap premise. See the [core receipt](../lean/stream_order_verification.txt)
and [Mathlib receipt](../lean-mathlib/stream_order_verification.txt).
