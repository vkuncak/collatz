# Exponentially many distinct isolated heights

[Guide](../guide/isolated_peaks.md) · [Chapter 15](../lean/book/Chapter15.html) ·
[Integer test](../lean/Collatz/PeakValues.lean) · [Lean proofs](../lean-mathlib/README.md#distinct-isolated-heights) ·
[Examples](../research_directions/isolated-peaks-2026-12-14/peaks.txt)

The [isolation theorem](neighbor_heights.md#isolation-under-sampling-by-squared-height)
gives a positive share of the sum of squares to isolated
rows. It allows different rows to contribute the same
number. We now count each height once. The new constraint
is local dominance over **all** neighbors in a fixed window.
The count is global over the full interval of starts.

## The count and its rate

Use the shortcut clock. Fix an integer radius $r\ge0$ and
a real number $0<\epsilon\le1$. At time $t$ put $Y_x=T^t(x)$
and take $0\le x<2^t$. Call $x$ isolated if
$$
 r\le x,\quad x+r<2^t,\quad
 Y_z<\epsilon Y_x\quad (0<|x-z|\le r).
$$
Thus **every** comparison uses two starts in the interval.
Put $u=9t/10$, $s=6\sqrt t$. Define $P_t$ to be the set
of **distinct** isolated heights in the band
$$
 3^{u-s}/27\le y<3^{u+s}.
$$
A single isolated witness suffices. Other occurrences may
fail isolation. There is no constraint on earlier columns.

For a positive integer $L$ take $\epsilon=1/L$. A second
version $P'_t$ uses the executable [`peakValues t r L`](../lean/Collatz/PeakValues.lean).
Keep the same isolation test. Replace the height band by
the two tests on the witness
$$
 |10h-9t|^2\le3600t,\qquad 3^h\le27Y_x,
$$
where $h$ counts odd inputs before time $t$. Since
$Y_x<3^h$ on a full binary period, $P'_t\subseteq P_t$.
The integer test expands the square and moves its negative
term to the right. Its list has no repetitions.

**Theorem.** For either version $P$, eventually
$$
 \frac{10^t}{500}<\sum_{y\in P}y^2\le 10^t,\qquad
 \frac{10^t}{500\cdot9^{u+s}}<|P|\le\frac{729\cdot10^t}{9^{u-s}} .
$$
Consequently
$$
 \lim_{t\to\infty}\frac{\log |P|}{t}
   =\log 10-\frac9{10}\log 9 .
$$
The logarithms are natural. This is the binary entropy at
$9/10$ expressed in nats. The exponential base is
$10/9^{9/10}=1.3841454884\ldots$.
The factor and radius are fixed before taking the limit.
The two versions can differ at finite times.

The general version uses [`peaks` and `peak_iff`](../lean-mathlib/CollatzAnalysis/DistinctPeaks.lean),
with [`peak_rate`](../lean-mathlib/CollatzAnalysis/PeakRate.lean).
The [bridge to the executable list](../lean-mathlib/CollatzAnalysis/PeakTest.lean)
proves the inclusions, bounds and logarithmic rate for the
length of that very list. The constants below leave room in
several steps. We do not use a threshold on $t$ determined
by the numerical examples.

## From a sliding window to a full binary period

Use radius $R=r+100$ for the lower bound. This makes the
event more restrictive and allows us to use the correction
estimate later. Slide the window from $x$ to $x+2R$ as in
[the preceding theorem](neighbor_heights.md#isolation-under-sampling-by-squared-height).
For $x<2^t$ the sum of all central squares divided by $10^t$
tends to $1/3$, so it eventually exceeds $33/100$. Of this
sum more than $1/20$ comes from isolated centers.

At most $2R$ windows cross the right edge. Each central
square divided by $10^t$ is at most $(R+1)^2(9/10)^t$ by
the lift formula. Thus the total lost is eventually below
$1/2000$. Move the index to the center of the window. We
obtain an isolated contribution from windows wholly inside
the interval, strictly greater than
$$
  \frac1{20}\frac{33}{100}-\frac1{2000}=\frac2{125}
$$
in the same units. See [PeakInterior](../lean-mathlib/CollatzAnalysis/PeakInterior.lean).

## Three tests that retain enough weight

Use the bijection between starts and parity words and the
law assigning mass $9^h/10^t$ to a word with $h$ rises.
The contribution $Y_x^2/10^t$ is this mass times the square
of the endpoint fraction $Y_x/3^h\in[0,1)$. Retain the
centers satisfying the following three tests.

| Test | Upper bound on the normalized loss | Reason |
| --- | --- | --- |
| $(10h-9t)^2\le3600t$ | $1/400$ | The expected square is $9t$ |
| Scaled correction $e\le100$ | $1/200$ | $\mathbb E e\le1/2$ |
| $Y_x/3^h\ge1/27$ | $1/729$ | Bound the discarded squared fraction directly |

The centered rise count changes by $+1$ on a rise and
$-9$ on a fall after scaling by ten and centering at $9t$.
Its mean increment is zero and its second moment grows by
nine per step. For the second test use
[the scaled shifted correction](neighbor_heights.md#how-much-can-all-the-gaps-contribute)
$e$ defined by $2^t(Y_x+1)=3^h(x+1+e)$. The three losses
sum to less than $1/100$. Independence between the tests
is unnecessary. The remaining contribution exceeds
$2/125-1/100=3/500$. See [RiseWindow](../lean-mathlib/CollatzAnalysis/RiseWindow.lean)
and [PeakWords](../lean-mathlib/CollatzAnalysis/PeakWords.lean).

## Why at most three witnesses per height?

Take two retained witnesses with the same height and the
same rise count. If their starts differ, they meet in balance
at a positive gap. This gap is at most the scaled correction
of the smaller start, hence at most 100. But $R\ge100$ and
a retained center strictly exceeds every neighbor in that
window. So the two starts agree.

Now fix only the height $y$. We have $y<3^h\le27y$. Two
possible rise counts differ by at most two. Hence a retained
word is uniquely identified by
$$
   (y,\ h\bmod 3).
$$
This injectivity assertion is about the retained subset.
A height in the original interval could occur more than
three times. Dividing the lower bound by three gives more
than $1/500$ for the sum over distinct retained heights.
The [Lean injection](../lean-mathlib/CollatzAnalysis/PeakTags.lean)
avoids any assumption about the total size of a fiber.

Every retained height belongs to $P_t$ and, for reciprocal
integer thresholds, to $P'_t$. For the upper bound take all
rows with multiplicity. The squared endpoint fraction is
at most one, so this normalized sum is at most one.

## From squares to cardinality

Every term of the distinct sum is at least $9^{u-s}/729$
and at most $9^{u+s}$. Applying these bounds term by term
gives the two cardinality inequalities. Upon taking logarithms
the errors are bounded by $6\sqrt t\log9+\log729$. Division
by $t$ gives the rate. See [PeakBand](../lean-mathlib/CollatzAnalysis/PeakBand.lean)
and [PeakRate](../lean-mathlib/CollatzAnalysis/PeakRate.lean).

## What the comparison with entropy tells us

The exponent itself is familiar. Counting all parity words
with rise frequency tending to $9/10$ gives that entropy.
Compare [Terras on the parity bijection](https://doi.org/10.4064/aa-30-3-241-252)
and [Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944)
on stochastic models. Our earlier [fixed-count entropy result](../research_directions/inverse-competition-2026-12-13/ENTROPY.md)
compares with [Leen, Theorem C and §6](https://doi.org/10.5281/zenodo.23268832).
At this frequency the fixed-count result gives the same
exponent for distinct endpoint residues without isolation.
Here we retain the exponential rate even when a witnessing
row must dominate every neighbor in a fixed window. We also
keep a positive lower bound on the **sum of distinct squares**
relative to $10^t$. This argument uses finite moment bounds
and the product limit. It requires no entropy theorem as an
assumption. We make no claim of priority across the literature.

**Open question** How quickly may the required radius or
factor grow with time while preserving exponentially many
different heights in this band? A single exceptionally
isolated maximum would leave this question unanswered.
