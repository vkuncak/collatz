# From one peak to almost every high start

[Guide](README.md) · [Proof](../research_report/many_peaks.md) ·
[Chapter 15](../lean/book/Chapter15.html) · [Word insertion](../lean/Collatz/PadClimbs.lean)

We have [one high start](wide_peaks.md) that beats a whole
window of neighbors. How typical is that among the high starts
themselves? We can answer this at one precise horizon.

Take all $(t+1)$-bit starts and go forward exactly $t$ shortcut
steps. This gives a complete binary period of starts. Choose
$1\le d<t$. In this interval
the height threshold $3^{t-d}$ tests **exactly** whether at most
$d$ steps were falls (`Neighbors.upper_band_iff`).

## Count four different things

At $t=16$, take $d=2$. Compare the height of each high start
with the four starts on either side, asking it to exceed three
times each of their heights. Require all eight neighbors to stay
in the band.

| What is counted | Number |
| --- | ---: |
| Starts above or at the cutoff | 137 |
| Different heights reached by those starts | 123 |
| Heights with just one witness in the band | 109 |
| Those singletons that also beat every neighbor as required | 103 |

[This sample](../research_directions/isolated-peaks-2026-12-14/many.txt) [NoLean]
is small enough to check by [direct enumeration](../research_directions/isolated-peaks-2026-12-14/many.py).
The first count is $1+16+\binom{16}2$. Each placement of up to
two falls gives one parity word, hence one starting number.

## A lower bound for the last count

Write $m$ for the base-two logarithm of the radius and $3^g$
for the factor, with integers $m\ge d$, $g\ge0$. Ask for a
**prominent** height (`Neighbors.prominent`), meaning one that
passes all four rows of the table.

Set $F=d+g$. To use the two-climb argument, reserve
$$
 A=(2^{F+1}-1)(m+1),\qquad B=(2^{F+1}-1)(2F+1)
$$
rises, $A$ before the first fall and $B$ immediately after it.
Place the $d$ falls anywhere in the remaining $t-A-B$ letters.
Inserting the reserved rises into this shorter word gives a
start beating every neighbor. If the same height occurred elsewhere
in the band, the two starts would have the same fall count and be
within $2^d$ of each other. The comparison already excludes that.

Thus every short word gives a different height. Put $P=A+B$.
The [Lean bounds](../lean-mathlib/README.md#the-share-of-high-starts) give
$$
 \begin{aligned}
 \text{prominent heights}&\ge\binom{t-P}{d},\\
 \text{high starts}&=\sum_{i=0}^d\binom ti .
 \end{aligned}
$$
Use zero for the lower bound if fewer than $d$ letters remain.
The fraction of high starts that could fail is at most
$d(P+d)/(t+d)$. This estimate is useful at large $t$.
At $t=16$ it leaves the table entirely to the computation.

## Growing all three parameters

**Theorem.** Fix $j\ge1$ and take any $t\ge16^j$. Among the
starts reaching $3^{t-j}$ or higher, except for a fraction
at most $15j/2^j$, the following hold together.

* No other start in the entire band gives the same height.
* Every one of the $2^{2^j}$ neighbors on each side belongs
  to this band and has less than $1/3^j$ of this height.

The possible exception tends to zero. For example, $j=12$
gives more than 95% for all $t\ge2^{48}$, with a factor of
531,441 and a radius of $2^{4096}$. This is a consequence of
the formula, without a search over these intervals.

The fraction refers only to the high starts. Most of the
$2^t$ starts in the band are far below this cutoff. The
[earlier entropy theorem](isolated_peaks.md) asks a different
question at a lower height scale.
