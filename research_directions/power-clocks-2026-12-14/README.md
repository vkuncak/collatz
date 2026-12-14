# Which columns matter?

[Guide](../../guide/fall_clock.md#which-columns-matter) ·
[Proofs](../../research_report/fall_clock.md#three-laws-for-the-same-discovery-time) ·
[Book](../../lean/book/Chapter14.html) ·
[Lean](../../lean-mathlib/README.md#which-columns-matter) ·
[Earlier high lists](../height-front-2026-12-14/README.md)

Give each different value $y$ a weight $y^p$ in its first
column anywhere in the table. We keep $0\le x<N$ fixed
as we compare deadlines. Count $0^0$ as one. For $N\ge2^t$
we find three limiting laws, with the change at power one.

## Exact examples

```sh
python3 -I -S powers.py | diff -u powers.txt -
```

[The script](powers.py) compares direct iteration of all rows
with propagation of first discoveries for 275 cases, including
incomplete periods. A repeated state has a successor already
encountered by the current time. The checks compare the
entire set of fresh entries at each column. The larger cases
use only fresh entries and test the maximum and the bounds on
the sum of squares at a binary deadline. Only the final display
rounds the exact rational shares.

At $t=20$ the [early shares](powers.txt) at a halfway cut
for the powers $0,1,2$ are about $96,69,9$ percent.
The normalized sum of squares decreases across several
successive examples and increases at the last one. No
conclusion about convergence follows from these finite data.

## Assigning a word to each value

[The limit argument](../../research_report/power_limit.md)
compares the actual squares with the cubes of the inverse
profile. In [the check](records.py), every word receives the
endpoints above the cutoffs of all preceding words and below
its own. The priority uses fewer rises, then shorter length,
then smaller affine constant. With all words up to time $t$
this must give each different value once. We also add the
increments in the cube of the maximum slope on the endpoint
residues, with no enumeration of all $3^t$ residues.

```sh
python3 -I -S records.py | diff -u records.txt -
```

This checks all 529 tables with $0\le t\le8$ and
$1\le N\le 2^t+2$, then the 16 binary tables through $t=16$.
Each membership decision is compared to a set of endpoints.
The final set must equal the result of direct iteration in
all the rows. The [output](records.txt) gives the two normalized
sums at each binary deadline. Their finite values need not
agree. A separate modular check uses all signed powers of
three with moduli $2$ through $128$ that are powers of two.
It checks a collision identity for adding short uniform
noise, an alternative to the Fourier calculation.

## Next comparisons

- Can we relate the moment growth to a typical log height
  and to the number of entries carrying most of the weight?
- Can the limiting constant for the square sum be enclosed
  effectively from the finite profile?
- What changes if the deadline exceeds the bit length?
  The lower estimate currently uses a full binary period.

## Biased words and real cutoffs

[The interval proof](../../research_report/biased_sources.md)
handles arbitrary prescribed prefixes. It comes from revisiting
[the earlier hashing argument](../word-growth-2026-12-13/HASH.md)
with a moving interval in place of the common residue condition.
The frequency of a short interval averaged over all multipliers
and translations controls the worst translation after averaging
over the powers of three. The [eleven Mathlib modules](../../lean-mathlib/README.md#biased-parity-words)
give an explicit finite bound and both uniform limits. The
separate joint limit involving the standardized rise count
has a written proof.

This allows estimating the biased weight of starts strictly
below $2^t/t^\lambda$ for small positive $\lambda$. To extend
the result to the first occurrence of each value, control
late changes to the threshold from competing words.

## Neighboring heights

[The guide](../../guide/neighbor_heights.md) asks how close the
sum of adjacent products is to the sum of squares. This time
use a **single column** $t$ and all $2^t$ starts with repetitions.
The normalized product limit for each fixed gap $d$ equals
the probability of a balanced meeting for parity letters with
rise probability $9/10$. The [proof](../../research_report/neighbor_heights.md)
combines the earlier synchronization question, the product
of two slope factors and the uniform endpoint law. See
[the Lean proof inventory](../../lean-mathlib/README.md#products-of-neighboring-heights).

```sh
python3 -I -S neighbors.py | diff -u neighbors.txt -
```

[The integer script](neighbors.py) compares weighted pairs on
the complete binary tree with a calculation using the exponent
gap and signed offset. All 216 tests agree. The [output](neighbors.txt)
reports enclosures of the limit through 64 steps with at most
2,000 retained unresolved states. When we discard a state,
keep its full possible contribution in the upper bound.
The factor 1/3 from the endpoint law cancels in the ratio.
The numerical bounds from this script are separate from
the three-step bounds proved in Lean.

## Gaps, isolated peaks and differences

[The report](../../research_report/neighbor_heights.md#how-much-can-all-the-gaps-contribute)
proves a strict sum bound over all positive gaps. One
reusable observation is to express the shifted correction
in units of the start. Each additional matching start
to the right needs a different whole unit. Apply the same
gap sum to two questions. Can one center dominate a whole
window? Can a fixed combination of columns cancel the
exponential growth? The [Lean proofs](../../lean-mathlib/README.md#sums-over-gaps-and-isolated-heights)
and [worked examples](../../lean/Collatz/IsolatedRows.lean)
require no comparison with the numerical enclosures above.
