# When does a new height count?

[Chapter 22](../lean/book/Chapter22.html) ·
[Proofs and Lean files](../research_report/discovery_mean.md) ·
[The problem with records](corner_records.md)

For the shortcut map $T$, keep only the first occurrence of
each integer anywhere in the table. What does the **last**
column add to the sum of squares? It can add a great deal
even if most entries have appeared before.

## Three paths, two discoveries

Take 40 starts, $0,\ldots,39$, and four steps. The binary
period is 16, so there are two full blocks and half of a third.
The [winning words](first_winners.md) at time four have
least sources $7,11,15$. The copies of each source are 16
apart. Their final heights are spaced by $H=3^h$ with $h$
the number of odd steps. The best earlier multiplier times
16 gives a second number $B$.

| Least source | $H$ | $B$ | Heights in range of starts | Predicted new |
| --- | ---: | ---: | --- | --- |
| 7 | 27 | 18 | 13, 40, 67 | 67 |
| 11 | 27 | 24 | 20, 47 | none |
| 15 | 81 | 54 | 80, 161 | 161 |

Take the heights between $2.5B$ inclusive and $2.5H$
exclusive. The row from 39 contributes 67, and the row from
31 contributes 161. Lean checks directly that these predictions
are exact here. The increase is $67^2+161^2=30410$.

## Why an integral with only one copy?

Now suppose $N=2^n$. There is only one copy per word.
Divide the height by $H$ to get a number $v$ in $[0,1)$.
The interval test becomes $v\ge b=B/H$. Weighting by the
square puts weight $H^2=9^h$ on the word and $v^2$ on
the position within the interval. Draw each bit with odds
nine to one in favor of a rise. This accounts for the word
weights exactly, as they sum to $10^n$.

The ratio $b$ usually stops changing long before the end.
The final position $v$ becomes nearly uniform even if we have
fixed the beginning. So $v^2$ on the retained interval
contributes about $\int_b^1 u^2\,du=(1-b^3)/3$. Uniformity
comes from averaging over words. We need no assumption that
a particular orbit behaves randomly.

With a partial period we instead shift an evenly spaced
grid by $v$. Each cutoff can split only one grid cell.
This makes the same integral work for **any** number of
periods bounded away from zero. [A narrow strip of rows](corner_records.md)
covers the remaining discrepancy with the true discoveries.

## The two changes of behavior

Give every different new height weight $y^s$ for $s>0$.
The rise probability becomes $3^s/(1+3^s)$. The normalized
sum at the last step tends to $J_s$ on the scale
$N^{s+1}\eta_s^n$, with $\eta_s=(1+3^s)/2^{s+1}$.

* At $s_*\approx0.4881$ the rise bias gives zero mean log
  multiplier. Only above this value is $J_s$ positive.
* At $s=1$ the scale stops shrinking from column to column
  in the same table. Above one it grows.

Thus there is a range $s_*<s<1$ in which the normalized
contribution has a positive limit even though the last
column is small compared with the total. For squares and
$2^n$ starts the one-column theorem proves a positive limit
on the $10^n$ scale. The [whole-table calculation](../research_report/power_limit.md)
compares this with all earlier discoveries.

## Which question should we ask next?

A new maximum, a high isolated row and a large aggregate
weight tell us different things. To find a record, keep the
boundary rows and compare the times on actual trajectories.
To understand powers, sum the discovery layers, paying attention
to the change at one. To investigate boundedness, go back to
[one fixed start](../research_report/multiplier_order.md)
and ask whether it can keep winning indefinitely. A small
fraction of winners at large times would still leave that
question open.
