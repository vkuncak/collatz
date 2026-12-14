# How many fall counts do we need?

[Full proof](../research_report/shortfall.md) · [Chapter 16](../lean/book/Chapter16.html) · [Last-step rule](last_step_counts.md)

Start with the number of different heights $U_d(h)$.
Here $h$ rises and $d$ falls take $t=h+d$ shortcut steps.
The starts have $t+1$ bits. We will compare what happens
as we add rises, keeping $d$ fixed in each table.

## The fourth layer

With four falls and at least three rises, exactly two
heights occur both after a last rise and after a last
fall. The [digit test](../lean/Collatz/FourFalls.lean)
can see why by looking just two steps ahead.

After the first pair of digits, there are four ways to
continue. Three of them end within two steps. A longer
comparison therefore has to follow the remaining choice.
It can use that same choice repeatedly. When only two
digits remain there are two ways to finish up to equality
of the heights. We have witnesses for both.

The [binomial bound](last_step_counts.md) overcounts by
exactly $h-2$ for $h\ge2$ in this layer. Could this small
example tell us anything about *large* fall counts?

## Comparing the first differences [NoLean]

Write $\Delta f(h)=f(h+1)-f(h)$. For example, at four
falls and $h=3$ the count is 15. One more rise gives 34.
The difference is 19. At five falls, starting from the
same time $t=7$ means starting with two rises. Take two
differences there.

| Falls | Counts in columns beginning at time 7 | First differences | Second difference |
|---:|---|---|---:|
| 4 | 15, 34 | 19 | |
| 5 | 6, 17, 44 | 11, 27 | 16 |

At this early time 19 and 16 still differ. Start at time 10
instead. The four-fall difference and five-fall second
difference are **both 83**. The two computations are
$206-123=83$ and $(417-219)-(219-104)=83$.
These small values come from the
[independent counter](../research_directions/isolated-peaks-2026-12-14/fibers.py).

## A sharp general test

**Theorem.** Fix $j\ge1$ and put $m=\lceil4j/3\rceil$.
For any $d\ge m$ take $d-j$ differences of the row at
$d$ falls, starting at total time $t$. It gives exactly
the same value as taking $m-j$ differences in the row
at $m$ falls, starting at that same time, provided
$t\ge d+(d+1)^2(d+2)$. No smaller $m\ge j$ works for
all larger layers even if we wait arbitrarily long.
See [the Lean proof](../lean-mathlib/CollatzAnalysis/AdjacentCounts.lean).

Each additional difference lowers the degree of a
nonconstant polynomial by one. So the highest $j+1$
coefficients in any larger layer can be recovered using
this one smaller layer. The first four highest-degree terms
come from four falls, the first five from six falls.

## The size of the shortfall

For every $d\ge4$ put
$$
 D_d(h)=1+\binom{h+d-1}d-U_d(h).
$$
The [shortfall theorem](../lean-mathlib/CollatzAnalysis/Shortfall.lean)
says that after $H=(d+1)^2(d+2)$ rises, the difference
of order $d-3$ of $D_d$ is identically one. Thus the
shortfall is then a polynomial with leading term
$$
 \frac{h^{d-3}}{(d-3)!}.
$$
There is also an estimate we can use much earlier. From
the third rise onward the shortfall is [at least](../lean-mathlib/CollatzAnalysis/FourthLayer.lean)
$\binom{h+d-6}{d-3}$. This has the same leading term.

The explanation is the [degree of the overlap](loop_spacing.md).
When we compare one layer to the previous one, the extra
term counts heights attained both ways on the last step.
After just enough differences this term disappears. One
difference sooner its leading coefficient is still visible.
That is why the smallest possible layer can be determined
exactly.
