# How many different heights stand out?

[Guide](README.md) · [Proof](../research_report/isolated_peaks.md) ·
[Chapter 15](../lean/book/Chapter15.html) ·
[Reproduce the table](../research_directions/isolated-peaks-2026-12-14/README.md)

Take all $2^t$ starts $0\le x<2^t$. Look down one column
of the shortcut table, $Y_x=T^t(x)$. We know from
[neighboring heights](neighbor_heights.md) that a positive share of
the sum of squares comes from heights much larger than their neighbors.
Could the same few numbers be turning up over and over?

## An experiment with whole numbers

Pick a radius $r$ and a positive integer $L$. Require the entire
window $x-r,\ldots,x+r$ to lie inside the interval of starts.
Call its center isolated if its height exceeds **$L$ times every
other height** in the window. Here the neighbors are other starting
values observed at the same time. No comparison with the next or
previous step of an orbit is involved.

Try $r=1$ and $L=3$. Filter the centers a little more. Count the
number $h$ of odd inputs to the $t$ steps. Keep the center if
$$
  (10h-9t)^2\le3600t,\qquad 3^h\le27Y_x .
$$
Finally, erase duplicate outputs. This is the Lean function
[`Neighbors.peakValues`](../lean/Collatz/PeakValues.lean).
At four steps it returns $13,17$. At five it returns $20,26,40$.
Both examples are proved by kernel evaluation.

| Steps | Passing starts | Distinct outputs | Wider height test |
| ---: | ---: | ---: | ---: |
| 4 | 2 | 2 | 2 |
| 9 | 54 | 54 | 55 |
| 16 | 7,010 | 6,217 | 6,349 |

The larger examples are [integer calculations](../research_directions/isolated-peaks-2026-12-14/peaks.txt) [NoLean].
The wider test keeps isolation and replaces both numerical
conditions by a single band on the output. Set $u=9t/10$ and
$s=6\sqrt t$. Keep all distinct heights in
$$
   3^{u-s}/27\le Y_x<3^{u+s}.
$$
Every output of the list qualifies, because $Y_x<3^h$ throughout
this interval of starts. For the wider test $L$ can even be real.

## The growth law

**Theorem.** For any fixed $r\ge0$ and $L\ge1$, let $P_t$ be
either collection of distinct heights, with integer $L$ for the list.
For all sufficiently large $t$,
$$
  \sum_{y\in P_t}y^2>10^t/500.
$$
The growth rate of their number is
$$
 \lim_{t\to\infty}\frac{\log |P_t|}{t}
 = \log 10-\tfrac9{10}\log9.
$$
Taking the exponential gives a growth factor of about $1.384$
per step, averaged over the whole time interval. This is a count
of **different values**. We allow one value to have other,
less conspicuous witnesses. It may also have appeared earlier.

## Why these tests work

Weight a word with $h$ rises by $9^h/10^t$. This is a probability
law under which each letter is a rise with probability $9/10$.
Multiplying this weight by $(Y_x/3^h)^2$ gives exactly the
normalized squared height. The rise count is concentrated around
$9t/10$. A very small endpoint fraction contributes little to
the sum. These two facts explain the numerical filters.

For the proof we may discard still more witnesses. Use a radius of
at least 100 and keep only those whose [scaled correction](neighbor_heights.md)
is at most 100. Two witnesses with the same rise count and the
same height would be at most 100 apart. Isolation rules that out.
Also $y<3^h\le27y$ allows at most three values of $h$ for a given
$y$. So this subset loses a factor of at most three on removing
duplicates. The [full argument](../research_report/isolated_peaks.md)
tracks every loss and bounds each remaining square above and below
to recover the count.

The entropy at $9/10$ is the familiar rate for words of that
frequency. Compare [Leen, Theorem C and §6](https://doi.org/10.5281/zenodo.23268832)
and the [fixed-count entropy calculation](../research_directions/inverse-competition-2026-12-13/ENTROPY.md).
Here the rate survives a simultaneous comparison with every
neighbor. The [Lean proofs](../lean-mathlib/README.md#distinct-isolated-heights)
include the passage from distinct squares to the length of the executable list.

**Open question** How fast can the radius and factor increase with
$t$ while retaining the same rate in this band?
