# How many entries would you cross out?

[Proofs and references](../research_report/high_losses.md) ·
[Read the Lean lesson](../lean/book/Chapter17.html)

Print the heights reached in exactly $t$ shortcut steps
from every $(t+1)$-bit start. Mark all entries at least
$3^{t-d}$. This is one part in $2\cdot3^d$ of the largest
entry plus one. To make a list of different marked heights,
keep the first occurrence and cross out every later copy.

At time 16 we get the following counts from [direct iteration](../research_directions/isolated-peaks-2026-12-14/top.txt).

| Fall budget $d$ | Marked rows | Crossed out | Different heights |
|---:|---:|---:|---:|
| 1 | 17 | 0 | 17 |
| 2 | 137 | 14 | 123 |
| 3 | 697 | 118 | 579 |
| 4 | 2517 | 582 | 1935 |

There is a simple prediction. Look one column earlier, at
$t-1$ steps from **$t$-bit** starts. Reduce the budget by one,
count the marks and subtract $d$. This is a lower bound on
the number crossed out for $1\le d<t$. It is exact through
three falls and for every allowed budget through time six.
From four falls and time seven on, it always misses something.

Why look one column earlier? A marked row uses at most $d$
even inputs. Heights from different counts of even inputs
cannot coincide. At exactly $i$ even inputs there are
$\binom ti$ starts. Our [last-step bound](last_step_counts.md)
leaves room for at most $1+\binom{t-1}i$ different heights
if $i\ge1$. Subtracting gives $\binom{t-1}{i-1}-1$ inevitable
crossings. Those binomial coefficients count precisely the
earlier marks.

Keep $d\ge2$ fixed as $t$ grows. The share crossed out is
asymptotic to $d/t$. For $d\ge4$ the share **missed by the
prediction** is asymptotic to $d(d-1)(d-2)/t^3$. Both shares
use the total number marked as denominator. These are statements
about extra copies. To count every row with a partner one would
also have to include the first occurrence of each repeated value.
