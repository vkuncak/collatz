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

## Next comparisons

- Can we relate the moment growth to a typical log height
  and to the number of entries carrying most of the weight?
- Does the square sum divided by $10^t$ have a limit?
  The rates on their own cannot ensure one.
- What changes if the deadline exceeds the bit length?
  The lower estimate currently uses a full binary period.
