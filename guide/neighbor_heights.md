# How similar are neighboring trajectories?

[Guide](README.md) · [Proofs](../research_report/neighbor_heights.md) ·
[Chapter 15](../lean/book/Chapter15.html) ·
[Reproduce the calculations](../research_directions/power-clocks-2026-12-14/README.md#neighboring-heights)

Imagine a long list of numbers. We learn that almost every
entry is equal to the next one. Does that tell us how much
we lose when replacing a square by the product with the
next entry?

## Eight starting points

Apply the shortcut map three times. Include the start 8
only to supply the neighbor of 7.

| Start | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Height | 0 | 2 | 1 | 4 | 2 | 2 | 8 | 26 | 1 |
| Number of rises | 0 | 2 | 1 | 2 | 1 | 1 | 2 | 3 | 0 |

The square sum is 769, but the sum of adjacent products is
only 268. The large entry 26 contributes 676 to the first
sum. Even counting the products on **both** sides of 26
gives only $208+26=234$. See [the small check](../lean/Collatz/HeightNeighbors.lean).

## A limit for a single column

At step $t$ write $Y_x=T^t(x)$ for each row. The first
start in a pair runs from zero through $2^t-1$. Keep
repetitions. For every fixed gap $d\ge0$,
$$
 \frac{\sum_x Y_x Y_{x+d}}{\sum_x Y_x^2}\to\rho(d).
$$
For $d=1$ the answer is about **one tenth**.

Why is this striking? [The earlier affine coalescence
theorem](collatz_research_guide.md#610-coalescence-of-two-affine-starts)
says that the fraction of inequalities $Y_x\ne Y_{x+1}$
goes to zero. Yet replacing each square with the product
with the next entry loses about nine tenths of the total.
The exceptional pairs matter enormously for this question.

There is an equivalent way to see the effect. The sum of
$(Y_{x+1}-Y_x)^2$ divided by the sum of $Y_x^2$ tends to
$2(1-\rho(1))$. The only boundary term when expanding the
squares comes from dropping 0 and inserting 1.

## Computing the number by following pairs

At step $t$ count the rises $h,h'$ in the two rows.
A **balanced meeting** means that the two outputs and
the two counts agree (`Neighbors.Met`). It persists if
we add $2^t$ to both starts. In our example the starts
4 and 5 have met in balance. Indeed 12 and 13 both reach
5 in three steps, with one rise each.

Now give the first row weight $9^h/10^t$. This is the
same rule as in [the chapter on distinct powers](fall_clock.md#one-fifth-in-the-last-column).
Each rise contributes a factor of three to the slope
numerator, and a square uses the factor twice. Let

* $L_t$ be the weight of rows already met in balance,
* $V_t$ be the sum of the smaller of the two row weights
  in each pair.

Then $L_t\le\rho(d)\le V_t$ **for every** $t$ and
the difference goes to zero. Each finite sum is rational,
so the bounds give an algorithm to approximate $\rho(d)$.
The small example gives $0.009\le\rho(1)\le0.128$.
Our finite product ratio $268/769$ is above that range.
The bounds apply to the limit.

## Why should a meeting probability measure heights?

First multiply the two slope factors. When the two parities
disagree, the total weight passed to the children of that
pair shrinks by two fifths. Repeated disagreements cannot
carry much mass. If the rows instead agree in parity over
a long interval without meeting in balance, a
[residue test](../research_report/neighbor_heights.md#why-the-bounds-meet)
leaves only a bounded number of possibilities when we fix
the beginning of the interval.

Second, return to actual heights. In a pair that has met,
the product is a square. For any fixed initial parity word
of the first row the remaining height factor $Y_x/3^h$
becomes [uniform on the unit interval](../research_report/biased_sources.md).
The mean of its square tends to $1/3$. That same factor appears in both sums and
cancels. The proof explains why a question about the sizes
of neighboring heights has an answer in terms of meetings.

## Proof status

[Lean](../lean-mathlib/README.md#products-of-neighboring-heights)
proves the product and difference limits, the finite bounds
and the three-step interval. The comparison with density one
uses [the earlier written proof](../research_directions/affine-coalescence-2026-12-12/COALESCENCE.md).
Compare [Leen's sharp rate for fair binary classes](https://doi.org/10.5281/zenodo.23268751),
[Said Duran's formalization](https://doi.org/10.5281/zenodo.23003524)
and [Gao's question](https://doi.org/10.1016/0012-365X%2893%2990240-T)
on the ordinary clock. [The tighter enclosure](../research_report/neighbor_heights.md#a-smaller-state-for-numerical-enclosures-nolean)
$0.099050\le\rho(1)\le0.099257$ uses an integer calculation
outside Lean.

## One row and a crowd of neighbors

At time four, starts 6 through 10 have heights
$$
 4,\ 13,\ 2,\ 17,\ 2.
$$
Both 13 and 17 exceed three times either immediate neighbor.
How much of the total sum of squares can such peaks account
for? Make the test harder in two ways. Increase the number
of neighbors required on either side and increase the factor
by which the center has to beat every one.

**Isolation theorem.** Fix any such radius $r$ and positive
integer factor $L$. Slide the window from $x$ to $x+2r$
for $0\le x<2^t$. The center has height $Y_{x+r}$.
Eventually **more than one twentieth** of the sum of the
central squares comes from centers exceeding all those
neighbors by a factor greater than $L$. We allow the
last few windows to go beyond the original interval.
[The Lean test](../lean/Collatz/IsolatedRows.lean)
also works on a window of radius zero.

The first clue is a term from the search for growing
orbits. With $h$ rises in a word of length $t$, we have
$$
 2^t(Y_x+1)=3^h(x+1)+R.
$$
Measure $R$ in units of the start by dividing by $3^h$.
Call this $e$. Every balanced partner to the right uses
up one possible integer gap from 1 through $\lfloor e\rfloor$.
Under the biased rise law the mean of $e$ is at most
$1/2$. Taking the integer part gives a strict saving,
even if we do so only on the words starting with four
rises. See [the two moments and the gap sum](../research_report/neighbor_heights.md#how-much-can-all-the-gaps-contribute).
We get
$$
 \sum_{d\ge1}\rho(d)\le296/625<1/2.
$$

Now choose a window with probability proportional to the
central square. For a single neighbor at gap $d$ the
probability of reaching even $1/L$ of the central height
tends to $\rho(d)$. Equality alone has the same limiting
probability. For all neighbors together, add the exclusion
probabilities. Every gap can occur twice. The [remaining
share](../research_report/neighbor_heights.md#isolation-under-sampling-by-squared-height)
has lower limit at least $33/625$, whatever fixed radius
and factor we chose. The proof allows the required time
to depend on both choices.

## Differences of any order

Subtract one height from the next. Repeat on the list of
differences. For the second difference we combine three
positions with coefficients $1,-2,1$. The limiting ratio
of its sum of squares to the original sum of squares is
$6-8\rho(1)+2\rho(2)$.

Try **any** fixed finite set of shifts and real coefficients.
Call the sum of the coefficient squares $B$. The ratio has
a limit between $33B/625$ and $1217B/625$. For nonzero
coefficients we retain the $10^t$ order of growth. The key
is the [same bound on the off-diagonal sum](../research_report/neighbor_heights.md#linear-combinations-of-shifted-columns)
that makes isolated peaks possible. The [Lean proofs](../lean-mathlib/README.md#sums-over-gaps-and-isolated-heights)
cover both conclusions.
