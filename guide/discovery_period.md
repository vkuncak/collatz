# When can we trust every prediction?

[Chapter 42](../lean/book/Chapter42.html) ·
[Proofs](../research_report/discovery_period.md) ·
[Extra rows](extra_rows.md)

Run the shortcut map from every start below $N$ for
$n$ steps. Whenever a new height $y$ is reached, we
want the inverse test to recognize it **by that date**.
The test divides $y$ by the best multiplier of any
path to it by then. If the rounded-down answer is
below $N$, the test succeeds.

This time we care about ordinary heights as much
as [running records](missed_runs.md). We only ask
whether anything is missed. Write $Q_n(N)$ for the
least number of extra rows the prediction would need
to cover all the original visits on time.

## Two visits to 71

| Start | Path | Steps | Odd steps | Estimate from this path |
| ---: | --- | ---: | ---: | ---: |
| 27 | $27,41,62,31,47,71$ | 5 | 4 | 28 |
| 55 | $55,83,125,188,94,47,71$ | 6 | 4 | 56 |

In a 28-row table the first line is a genuine miss.
In a 56-row table the second line looks just as bad
when considered alone. But the first line already
predicts 71, since $28<56$. Keeping the best of
**all** the paths matters.

## An exact test on complete blocks

Take $N=2^r m$ with $r\ge2$. Here $m$ need not be odd.
Every discovery through step $r+2$ is predicted.
At $r+3$ there is at most one miss. It occurs exactly
when $3^r m$ leaves remainder 7 on division by 8.
The unique missed height and the row giving it are
$$
          y=\frac{3^{r+2}m+1}{8},\qquad x=N-1 .
$$
The estimate is exactly $N$. For 28 rows the formula
gives 71. For 56 rows with $r=3$ the test fails to
find an exception, as $27\cdot7\equiv5\pmod8$.

The proof is short enough to follow by hand. After
$r$ steps, a row with $k$ rises is at most $3^k m-1$.
In the next three steps only two of the eight endings
can give a problem. Every potential miss of lower rise
count is rescued, just as 27 rescues 55.

## How much of the table size matters?

Fix a horizon $n\ge5$. We know the cost repeats in
the cutoff $N$ with period $2^n$ once $N\ge2^n$.
Even the answer to **“Is $Q_n(N)>0$?”** has least
eventual period $2^n$.

For six steps, the cutoff 40 has one miss, 152. The
cutoff 72 has none. Add 64 to both cutoffs as many
times as you like and the disagreement persists.
For general $n$ take $r=n-3$. Adding an odd multiple
of $2^{n-1}$ changes $m$ by an odd multiple of four,
turning remainder 7 into 3. Any proposed period not
divisible by $2^n$ can be multiplied up to just such
a shift. It therefore fails arbitrarily far out.

This is a limit on what the low bits alone can tell
us about the table. The test above is itself a quick
calculation on a family of cutoffs with large periods.
For a positive allowance of extra rows we still have
[the first failure theorem](extra_rows.md).
