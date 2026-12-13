# How much can a visitor save?

Let $x$ return to $y$ in the section $S=20+27\mathbb N_0$
after $t$ shortcut steps, with $h$ odd and $e=t-h$ even inputs.
Include the departure, exclude the arrival. Suppose each input
plus one is at least $M>0$.

**Short visitor theorem.** There is a positive $m\equiv3\bmod4$
with $T^u m=y$, $u\le t+1$, and
$$
   \frac{m+1}{x+1} < \frac89
   \left(\frac{3(M+1)}{4M}\right)^e.
$$
Every halving contributes, even when separated by long odd runs.
The deadline is part of the conclusion. There is no requirement
that $m$ belong to the section.

## Proof

The [landing balance](README.md) gives $h-e\le c(y)$.
Take $r=\max(1,h-e)$, so $4y+1=3^{r+2}w$ with $w$ positive.
Set $m=2^{r+1}w-1$. The next $r+1$ steps are odd, then 01
takes us to $y$. Indeed the shifted value after the odds is
$3^{r+1}w=(4y+1)/3$, which is 3 modulo 4. Since $t\ge3$ and
$e\ge1$, the cost is $r+3\le t+1$.

Odd steps multiply the shifted value by $3/2$. Even steps
multiply it by at most $(M+1)/(2M)$. Therefore
$$
 \frac{m+1}{x+1} < \frac89\left(\frac23\right)^r
 \frac{y+1}{x+1}
 \le\frac89\left(\frac32\right)^{h-r-e}
 \left(\frac{3(M+1)}{4M}\right)^e.
$$
The first exponent is nonpositive. This uses the odd-run
inverse as in the [lap argument](../optimal-prefixes-2026-12-13/CYCLE_RANKS.md)
and chooses the number of ternary factors using the forward path.

## When arrivals stop

If no source in $[1,B]$ reaches $y$ within $t+1$ steps,
every input of the segment exceeds $B$ by its remaining path to $y$.
Use $M=B+2$. Then
$$
  \left(\frac{4M}{3(M+1)}\right)^e < \frac{8(x+1)}{9M}.
$$
For $B\ge2$ this bounds $e$ logarithmically in the relative height.
For instance at $B\ge32$ and $x+1\le15M/8$ there is exactly one
even step, since $(136/105)^2>5/3$.

On the orbit from $n$ let the segment begin at date $i$ and end
at $j=i+t$. Count sources up to $B$ arriving by each date plus
a fixed slack $L$. Suppose the count is unchanged from $a$ to $j$
and $a+2\le i$. The required exclusion holds if the path is simple
from $a$ through $j+a+L$, or on a cycle of least period $p$ if
$j+L<p$. Indeed $a+u<j$ for the visitors in question. A small
source present already at $a$ would force a repetition by
[the arrival argument](../../lean/Collatz/Arrivals.lean).
This comparison still allows the height $x$ to grow between gaps.

## A numerical minimum

Let $x$ be the least nonconverging member of $S$, if one exists.
Then $e\le12$. The [verified initial segment](../../lean/README.md)
allows $M=1000$. The visitor also fails to converge.
If $3\nmid m$, the [merger bound](../adjacent-runs-2026-12-12/BOUND.md)
gives a section member $z$ with the same eventual orbit and
$3z\le128m+28$. If $3\mid m$, the first two steps are odd and
$4T^2m=9m+5$, so $z=16T^2m=36m+20\in S$ works.
Thus $3(x+1)\le128(m+1)$. But
$1024\cdot3003^{13}<27\cdot4000^{13}$, so $e\ge13$ is impossible.

The same comparison applies to the smallest section member
eventually reaching a particular nontrivial cycle. It may be
outside the cycle. The minimum **on** a cycle need not satisfy
this minimality condition.

[ShiftCost](../../lean/Collatz/ShiftCost.lean),
[ScaleCost](../../lean/Collatz/ScaleCost.lean),
[EvenCap](../../lean/Collatz/EvenCap.lean) and
[LandingVisitor](../../lean/Collatz/LandingVisitor.lean) prove
the estimates, both arrival implications and the conditional
bound of twelve. [Axiom checks](../../lean/landing_visitor_verification.txt).
The merger argument supplying the minimality hypothesis is a
written proof with the earlier finite certificate.
