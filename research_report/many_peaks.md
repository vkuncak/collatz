# Almost every high start has a unique and isolated height

[Guide](../guide/many_peaks.md) · [Chapter 15](../lean/book/Chapter15.html) ·
[Core injection](../lean/Collatz/PadClimbs.lean) · [Mathlib proofs](../lean-mathlib/README.md#the-share-of-high-starts) ·
[Examples](../research_directions/isolated-peaks-2026-12-14/many.txt)

The [two-climb theorem](wide_peaks.md) compares an individual
start with all its neighbors in a growing window. The question
here is how often that theorem applies among starts above a
specified threshold. We keep the same starting set for the
numerator, denominator and every comparison.

## A finite proportion bound

Take $t$ shortcut steps on the **$(t+1)$-bit band**
$I_t=[2^t,2^{t+1})$. Let $Y_x=T^t(x)$. Choose integers
$1\le d<t$, $m\ge d$, $g\ge0$. Call $x\in I_t$ **high** if
$Y_x\ge3^{t-d}$. Call a high start **prominent** if

1. the whole window $[x-2^m,x+2^m]$ lies in $I_t$,
2. $Y_x>3^gY_z$ for every other start $z$ in this window, and
3. $x$ is the only witness for $Y_x$ in **all of** $I_t$.

Let $H$ be the number of high starts and $C$ the number of
distinct heights of prominent starts. By the uniqueness condition,
$C$ is also the number of prominent starts. Set $F=d+g$ and
$$
 A=(2^{F+1}-1)(m+1),\qquad
 B=(2^{F+1}-1)(2F+1),\qquad P=A+B.
$$

**Theorem.** With a zero lower bound when $t-P<d$,
$$
 \binom{t-P}{d}\le C\le H=\sum_{j=0}^d\binom tj,\qquad
 1-\frac{C}{H}\le\frac{d(P+d)}{t+d}.
$$

It follows that the proportion tends to one whenever the
right-hand side tends to zero. This includes fixed $d,g$ and
$m=o(t)$ with $m\ge d$. All three parameters can vary. There
is no implied density statement among starts below the cutoff.

## From a height threshold to words

For a $(t+1)$-bit start, the [budget theorem](../lean/Collatz/WordGrowth.lean)
at $d<t$ reduces, by cancelling $2^t$, to
$$
 Y_x\ge3^{t-d}\quad\Longleftrightarrow\quad
 \operatorname{falls}(t,x)\le d.
$$
There is exactly one start in $I_t$ for each parity word of
length $t$. It is the least source of that word plus $2^t$.
Thus the $j$-fall layer has $\binom tj$ starts. Summing gives
$H$. See [HighBand](../lean-mathlib/CollatzAnalysis/HighBand.lean),
especially `high_by_budget`, `layer_size` and `high_count`.

## A direct injection into heights

Suppose $t-P\ge d$. Take a word of length $t-P$ with exactly
$d$ falls. Insert $A$ rises at its beginning and $B$ just
after its first fall. Such a fall exists. The original word
can be recovered by deleting the inserted letters.

The extended word begins $1^a0\,1^B$ for some $a\ge A$.
Use its unique start $x\in I_t$. The [margin lemma](../lean/Collatz/WidePeaks.lean)
puts the whole window in $I_t$. Since $t\ge a+1+B>2F$ we have
$x\ge2^{F+1}$. The [continuation bound](wide_peaks.md#any-continuation-that-keeps-its-fall-budget)
therefore gives $Y_x\ge3^g(Y_z+1)$ for every rival in the
window. Finally, another witness for $Y_x$ anywhere in $I_t$
must have exactly $d$ falls by the threshold equivalence applied
to the successive budgets. The [uniqueness lemma](../lean/Collatz/TwoLongRuns.lean)
excludes this, since $2^m\ge2^d$. Thus different extended words
give different heights. Counting the shorter words proves the
lower bound.

[PadClimbs](../lean/Collatz/PadClimbs.lean) proves the word
construction and the injection (`short_word_peak` and
`peak_height_inj`). [HighBand](../lean-mathlib/CollatzAnalysis/HighBand.lean)
proves the cardinality result (`padded_count`).

## The cost of reserving positions

The elementary estimate
$$
 H\le\binom{t+d}{d}
$$
follows by induction on $d$ using Pascal's rule. Equivalently,
append a string of $d$ bits that brings the fall count up to $d$
and keep the original prefix. Set $N=t+d$, $U=\binom Nd$.
Deleting at most $P+d$ positions from $N$ destroys at most
$(P+d)\binom{N-1}{d-1}$ subsets of size $d$. The remaining
positions number $\max(0,t-P)$. Thus
$$
 C\ge U\left(1-\frac{d(P+d)}N\right).
$$
When the parenthesis is positive, replace $U$ by $H\le U$.
Otherwise the bound on the proportion is automatic. The
[Mathlib proof](../lean-mathlib/CollatzAnalysis/PeakShare.lean)
uses integer inequalities before division and proves the limit
for varying parameters (`finite_share`, `share_bounds` and
`share_tends_one`).

## A growing radius, factor and fall budget

**Corollary.** For $j\ge1$ and every $t\ge16^j$, take
$d=g=j$, $m=2^j$. Among starts with $Y_x\ge3^{t-j}$,
apart from a fraction at most $15j/2^j$, each height has
exactly one witness in the band and exceeds $3^j$ times
every neighboring height to distance $2^{2^j}$ on both sides.

Indeed $F=2j$ gives
$$
 P=(2^{2j+1}-1)(2^j+4j+2).
$$
Using $j\le2^j$ gives $P+j\le15\cdot8^j$. Substitute into
the fraction bound. The exception tends to zero uniformly
for all such $t$ as $j\to\infty$. See
[GrowingShare](../lean-mathlib/CollatzAnalysis/GrowingShare.lean),
`growing_share` and `growing_limit`.

The cutoff is $1/(2\cdot3^j)$ of $M(t+1,t)+1$. This differs
from taking a fixed fraction of the maximum, where $d$ can
instead be held fixed.

## Which comparison changed?

[Terras](https://doi.org/10.4064/aa-30-3-241-252) and
[Everett](https://doi.org/10.1016/0001-8708(77)90087-1)
supply the classical setting for the parity count. The
[earlier uniform binomial estimate](fall_clock.md#a-binomial-bound-uniform-up-to-the-maximum)
counts distinct values **up to** a deadline, and compares them
to a binomial coefficient within constant factors. Here the
time is exact, the band occupies one complete period, and
we control the loss from both repetitions and local comparisons
relative to an exact count of starts. The [fixed-window theorem](isolated_peaks.md)
keeps a linear fall count near $t/10$ and uses squared weights.
The present elementary estimate is useful for much smaller
fall budgets. Its loss bound becomes vacuous near $t/10$.
We do not assert priority over the literature.

**Open question** How many distinct heights are lost to
repetitions at each fixed fall count? The proportion bound
alone does not determine the integer deficit.
