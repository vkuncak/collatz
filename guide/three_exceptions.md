# Just three positive heights disappear

[Proof](../research_report/three_exceptions.md) ·
[Lean lesson](../lean/book/Chapter17.html) ·
[Direct enumeration](../research_directions/isolated-peaks-2026-12-14/odd_only.txt)

After seven shortcut steps, look first at $128\le x<256$.
If we discard the even starts, [six heights disappear](six_exceptions.md).
Now start lower, taking $1\le x<128$. We lose only **three**
heights, namely $728,121,80$.

What saved the other values? In the lower interval, paths
with different numbers of rises can end at the same height.
Consider $13$. The starts with three rises and four
falls reaching it are $56$ and $58$, both even. In the earlier comparison with exactly three
rises there was no suitable odd witness. But an odd start
with **four** rises works.
$$
19\to29\to44\to22\to11
\to17\to26\to13.
$$

## What happens at later times?

For $t\ge5$ start anywhere in $1\le x<2^t$.
Two of the three missing heights are always $3^{t-1}-1$
and $(3^{t-2}-1)/2$. The last depends on the time.

| Time | Third missing height |
|---|---|
| Odd | $3^{t-3}-1$ |
| Even | $(3^{t-4}-1)/2$ |

The reason is a restriction on the fourth value of any
path from an odd number. It cannot be $5\bmod9$.
Working backwards with at most three falls available
takes the two candidates to fourth values of the form
$3\cdot2^{h-1}-1$, with $h=t-3$ or $t-4$. One is forbidden.
The other has a direct construction, of which $19$ is
the example above.

The time and interval matter here. An odd path can still
reach one of the missing values at a different time or
from outside the interval.
