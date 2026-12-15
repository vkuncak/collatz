# Fourteen values cover twelve leading positions

[Chapter 59](../lean/book/Chapter59.html) ·
[Guide](../guide/top_bits.md) ·
[Lean queries](../lean/top_bits_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#38-fourteen-values)

This is a result about **exact** $T$, with the obligatory halving
included in an odd step. The search grew out of watching selected
digits of an unsigned computation. Here there is no upper bound
on an input, no reduction modulo a machine word, no cycle
hypothesis and no assumption about convergence.

## Twelve leading positions

Take $n+1\ge14$ consecutive values from any positive orbit.
Let $H$ be their maximum and $A$ their bitwise OR.
For every $b$ with
$$
                2^b\le H<2^{b+12},
$$
some value in this window has bit $b$ set. Equivalently,
if $k$ is the number of bits of $H$ and $d=\max(0,k-12)$,
$$
                  \lfloor A/2^d\rfloor=2^{k-d}-1 .
$$
The bits refer to the same columns in all rows. Do not shift
each value separately to give it the same leading position.

[TopTwelve](../lean/Collatz/TopTwelve.lean) proves both forms.
The usual continuation through $1,2,1,\ldots$ is allowed. The
[earlier OR identity](global_residue.md#exact-trajectories-have-no-missing-columns)
covers all positions by time $x$ from $x>0$. Here the time
is independent of $x$ and only the top positions are promised.

A consequence for a record at time $t\ge13$ is that **all of its
top twelve positions have appeared in the last fourteen values**
including the record. The same applies to any 14-value window
containing a maximum of a longer observed segment. In particular,
one may center the observation on a maximizing trajectory for
$M(k,t)$ when the endpoint is also a record on that trajectory.

## Two exact obstructions

| First value | Number of values | Maximum | OR in binary | Missing position |
|---:|---:|---:|---|---:|
| 164022 | 13 | 788210 | `11111111111011111111` | 8 |
| 14563 | 14 | 32768 | `1111111111110111` | 3 |

The first maximum has 20 bits. Position 8 is the twelfth
from the top. Thus **13 values do not suffice**. In the second
row $14563,21845$ are followed by the twelve powers of two from
$2^{15}$ down to $2^4$. Position 3 is the thirteenth from the
top. Thus **14 values do not guarantee 13 leading positions**.
Lean checks both obstructions by kernel reduction. Statements
for all windows of a minimum length inherit the failures at any
shorter minimum length or larger required coverage.

## One finite graph for arbitrarily large integers

Fix $b$ and suppose the digit is absent. The first crossing
of $2^b$ from below would have the digit set, since
$T(x)\le2x$. From above the threshold, absence of the digit
forces $x\ge2^{b+1}$, and then $T(x)\ge2^b$. Thus the whole
window must stay at least $2^{b+1}$ and below $2^{b+12}$.
It suffices to consider its first 14 values, even when $H$
is attained later.

For $b\ge5$ put $D=2^{b-5}$ and write $x=Du+r$ with
$0\le r<D$. Keep the row $u$ and discard $r$. The conditions
become
$$
               64\le u<2^{17},\qquad
               \lfloor u/32\rfloor\bmod 2=0 .
$$
For an even input the next row is exactly $\lfloor u/2\rfloor$.
For an odd one it is
$$
       \left\lfloor\frac{3u}{2}+\frac{3r+1}{2D}\right\rfloor
       \in \{\lfloor3u/2\rfloor,\lfloor3u/2\rfloor+1\}.
$$
The second term is less than $3/2$, and the first has fractional
part at most $1/2$. This explains why dropping an arbitrary
number of digits costs only one extra odd edge. See
[BitRows](../lean/Collatz/BitRows.lean).

Use every such edge between allowed rows, even when the
discarded digits would make different steps incompatible.
Any true counterexample supplies a 13-edge path in the graph.
The reverse implication is unnecessary. In particular one may
discard the low digits **afresh at every step**.

Mark all allowed rows, then replace the marks by those allowed
rows with a previously marked successor. By induction the
marks after $i$ rounds describe exactly the possible starts
of $i$-edge graph walks. [BitViews](../lean/Collatz/BitViews.lean)
proves this specification for the array calculation.
Initially there are 65,504 marks. After 11 and 12 rounds
the independent diagnostic counts are 83 and 38. At round
13 there are none.

For $0\le b<5$ test directly the starts below $2^{b+12}$,
126,976 cases in total. [TopGrid](../lean/Collatz/TopGrid.lean)
proves that these two computations suffice for every positive
integer, including starts much larger than any machine word.
[TopTest](../lean/Collatz/TopTest.lean) uses one compiled
evaluation axiom for the combined check. The method needs two
successive Boolean layers of 131,072 entries for the large
positions, independent of the scale. Lean itself needs additional
memory.

**Open question.** For a prescribed number of leading positions,
what is the least window length guaranteeing that every one
of them is set somewhere? Extra edges can produce fictitious
cycles, so a surviving graph path is not a lower bound.

## Relation to other digit methods

[Chen (2013), Theorems 1 and 3](https://arxiv.org/abs/1301.3125)
gives cellular automata representing iterates. The ternary
one simulates the shortcut. The binary one suppresses trailing
zeroes and uses a different clock. Here we deliberately allow
several successors to avoid recovering the discarded digits.
Only the absence of a graph walk is used.

[Galoppo (2026), §3](https://doi.org/10.5281/zenodo.23454298)
studies increments of the leading and trailing positions under
$U(x)=3x+2^{v_2(x)}$ until a power of two is reached. Its
indicator bits move with the trailing position. Our question
keeps the place values fixed over the window. It involves
neither time averages nor an equidistribution premise.

We also checked the digit and modular graph references in
the [book survey](../lean/book/related-work.html#lit-machine)
and searched for bitwise OR, leading digits, binary windows
and bit patterns. We have not found this particular sharp
pair of constants in the works examined. This is a comparison
with those sources only.
