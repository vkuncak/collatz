# Three exceptions below a power of two

[Guide](../guide/three_exceptions.md) · [Chapter 17](../lean/book/Chapter17.html) ·
[Integer classification](../lean/Collatz/FirstLoss.lean) ·
[Cardinality proof](../lean-mathlib/CollatzAnalysis/FirstExceptions.lean)

## The first block

**Theorem.** Take $t\ge5$. Among all heights $T^t(x)$ with
$1\le x<2^t$, exactly three cannot be obtained by restricting
to odd $x$ in that range. The heights are
$$
 3^{t-1}-1,\qquad \frac{3^{t-2}-1}{2},\qquad
 \begin{cases}
   3^{t-3}-1 & t\text{ odd},\\
   (3^{t-4}-1)/2 & t\text{ even}.
 \end{cases}
$$
Including zero among the starts adds exactly one further loss,
zero itself. The values are strictly decreasing as listed.
Lean proves the classification in `Fibers.initial_missing_iff`
and the counts in `CollatzAnalysis.Collisions.three_exceptions`
and `CollatzAnalysis.Collisions.four_initial`.

The [noninitial blocks](six_exceptions.md) lose six heights
at $t\ge6$. Why do they behave differently? In the first block,
paths with different numbers of rises can end together.
At seven steps $x=56$ and $x=58$ reach $13$ with three
rises. Both are even. The odd start $19$ reaches the same
height with four rises.

## A forced final step

**Lemma.** Start odd and take at least four steps. If the final
value $y$ is $-1\bmod9$, the last step was a rise or the last
four steps were all falls.

After the first step every value is prime to three. Each rise
ends at $2\bmod3$. If the final step is a fall, the preceding
value $2y$ is $1\bmod3$, forcing another fall. An odd predecessor
of $4y$ would be $(8y-1)/3$, divisible by three, at a positive
time. Thus the previous value was $8y$, again $1\bmod3$.
The fourth fall follows.

**Lemma.** From an odd start the fourth value cannot be
$5\bmod9$. If it were, its odd predecessor would be divisible
by three. Two reverse doublings give $1,2\bmod9$ at steps
three and two. The previous value would then be either $4\bmod9$
or $1\bmod3$. Both contradict the first rise.
See [ForcedEnd](../lean/Collatz/ForcedEnd.lean).

## Which candidates survive?

By the digit classification within a single rise count, the
only candidates have one rise or one to four falls. Zero rises
would force $x=0$. The start $3$ covers the low candidate with
one rise. Write $h=t-d$ and $Y=3^h-1$. The candidates with odd
$d$ have height $Y$ and those with even $d$ have height $Y/2$.
For $h\ge1$ the latter has only one predecessor, $Y$. Removing
this last fall reduces the problem to hitting $Y$ in $h+1$ or
$h+3$ steps.

At time $n$, allow any $x<2^{n+1}$ to account for that optional
final fall. If there were fewer than $h$ rises the height would
be strictly less than $2\cdot3^{h-1}\le Y$ by the
[affine progression bound](../lean/Collatz/ThreeHigh.lean).

* At time $h+1$ there is at most one fall. Work backwards from
  $Y$. As long as the shifted value $y+1$ is divisible by three,
  a final fall would force two. Thus all the last $h$ steps are
  rises. The first value after the start would satisfy
  $T(x)+1=2^h$, impossible for an odd start.
* At time $h+3$ there are at most three falls. The forced final
  step lemma strips $h-1$ rises, giving $T^4(x)=3\cdot2^{h-1}-1$.
  For even $h$ this is $5\bmod9$, impossible. For odd $h$ take
  $n=(2^{h-1}-1)/3$ and $x=3+16n<2^{h+3}$. Its first four
  letters $1100$ give $2+9n$. The next $h-1$ rises reach $Y$.

Of $t-3$ and $t-4$ exactly one is even, so exactly one of the
last two candidates survives. This also proves there are no
other losses. [Direct enumeration](../research_directions/isolated-peaks-2026-12-14/odd_only.txt)
checks the lists through $t=16$.

## Relation to inverse counting

The earlier [inverse cost comparison](../research_directions/inverse-competition-2026-12-13/ODD_RATE.md)
uses [Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185)
and [Leen](https://doi.org/10.5281/zenodo.23268832) for an exponential
rate at fixed odd-map depth. Here the number of shortcut steps
is fixed, and we must compare witnesses **across** different
odd counts. The direct congruence arguments above do not
depend on either rate theorem. We make no priority claim.
