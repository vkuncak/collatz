# How often must one particular bit be set?

[Chapter 52](../lean/book/Chapter52.html) ·
[Proofs](../research_report/digit_frequency.md) ·
[Lean checks](../lean/CheckDigits.lean)

Follow the **exact** shortcut $T$. Number the bits of
each input from zero at the right. Count the inputs
with bit 31 set, calling their number $H$. There is
a constraint on any nontrivial cycle of $t$ steps.
$$
                    31t\le20852H .
$$
This is more than one visit per 673 steps on average.
On any hypothetical positive trajectory never reaching
1, the lower limiting frequency is at least the same.
For the actual finite inequality, if $x<2^{k+20}$ then
$62t\le41704(H+1)+1265k$ at every time.

## Try it with a smaller word

The exact numbers $19,29,44$ have low three bits
representing $3,5,4$. From 3 the four-bit machine
predicts 5 correctly. From 5 it predicts 0. Why the
error? At 29 the fourth bit, worth 8, was set.
The three lower bits cannot predict through that
step on their own.

Now use 31 low bits. A [different finite check](../lean/DigitScan.lean)
from the two convergence scans bounds the number of odd
inputs on every machine segment. Up to and including the
input with the set bit the parities are all correct.
Then pay for one more segment. Too few such restarts
would leave too few odd inputs to sustain height.
The [transfer argument](../lean/Collatz/DigitCharge.lean)
uses no probabilistic assumption.

## Two uses

* **Exact arithmetic.** Search until bit 31 is set or
  the current value is at most $2^{20}$. For $x<2^{64}$
  at most 1571 applications of $T$ suffice. The bounded
  [first-hit program](../lean/Collatz/DigitGate.lean) works
  for arbitrarily large starts too. If no test succeeds
  in the first 673 inputs, the next value is already
  strictly below the positive start.
* **Unsigned arithmetic.** In the [64-bit loop](machine_words.md)
  a trajectory avoiding both exits would have to set
  bit 31 at least once per **block** of 1306 inputs after
  the first step. Here we have both an upper and a lower
  size bound, hence a uniform gap bound.

The frequency test complements the qualitative graph
criteria of [Monks et al.](https://arxiv.org/abs/1204.3904).
For other methods using the same graphs see
[Nashida on isolated expanding cycles](https://doi.org/10.5281/zenodo.23081448)
and [his modulo-eight alternatives](https://doi.org/10.5281/zenodo.23081492).
The [literature page](../lean/book/related-work.html#lit-machine)
distinguishes the lifting and ranking results from this
specific finite score estimate.

## The reverse implication

[Counting two columns](machine_criterion.md) gives an
equivalent formulation of unsigned termination at width
$b+1$. Ask whether the odd-count excess $5h-3t$ stays
bounded on exact walks with bit $b$ clear. The optimal
bound at bit 31 is 104. At bit 63 even finiteness is open.
