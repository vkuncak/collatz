import Collatz.WholeLayers
import Collatz.PowerLimit

/-!
# The same total read by height or by time

Look at the heights in the whole table from two directions.
Reading by **time**, charge each height to the first column
where we see it. Reading by **height**, group the heights
by their remainder after division by $3^n$. In each class the
best multiplier $U_n(y)$ of an inverse path gives a ceiling
(as in Chapter 13, `FirstRows.profile`). Divide the heights
by the number $N$ of starting values.

For now, keep the number of steps $n$ fixed and let $N$ grow.
The heights in one class are spaced $3^n/N$ apart after division.
At this scale the additive shifts of the finitely many lines
disappear. Integrating $x^s$ up to the ceiling gives
$U_n(y)^{s+1}/(s+1)$. Average over the $3^n$ classes
(`CollatzAnalysis.Survival.profileMoment`).

Both counts describe the same limit. We get an
[exact identity](results.html#r-profile-series) at each depth,
$$
 \sum_{i=0}^n\eta_s^i a_s(i)
  =\frac{1}{3^n}\sum_{y=0}^{3^n-1}\frac{U_n(y)^{s+1}}{s+1}
 \qquad(s>0).
$$
Here $a_s(i)$ is the integral average in Exercise 22.2. The
identity relates two finite expressions. For a **finite**
number of starts we still need the error estimate.
-/

namespace Collatz.Multiplier

open FirstRows

/-!
## Exercise 22.3

**Statement.** Find $a_2(2)$ from the inverse profiles at
depths 1 and 2, without enumerating the winning words.
The book stores $2^n U_n(y)$ as an integer. The sums of
their cubes (`FirstRows.profileCubes`) are 43 and 1545.

<details class="proof" markdown="1">
<summary>Solution</summary>

Divide the two sums by $3\cdot 3^n\cdot 2^{3n}$.
Subtracting cancels the terms at times zero and one.
The difference $1545/1728-43/72=19/64$ is
$(5/4)^2 a_2(2)$. Thus $a_2(2)=19/100$.

</details>
-/

theorem two_profile_steps :
    profileCubes 1=43 ∧ profileCubes 2=1545 ∧
    (profileCubes 2*72-profileCubes 1*1728)*4^2*100=1728*72*5^2*19 := by
  decide +kernel

/-!
## What the last column keeps

Now let $n$ grow and take $N\ge c2^n$ for any fixed $c>0$.
For $s>1$ we know $\eta_s>1$ and $a_s(i)\to J_s>0$.
Divide the time sum by $\eta_s^n$. At a fixed distance $j$
from the end the term tends to $J_s\eta_s^{-j}$.
A geometric series bounds the tail, so the limit of the
whole sum is
$$
 L_s=\frac{J_s}{1-\eta_s^{-1}}
$$
(`CollatzAnalysis.Survival.wholeMean`). Thus the
[last column's fraction](results.html#r-power-limit) tends to
$J_s/L_s=1-\eta_s^{-1}$. Taking $s=2$ gives the promised
**one fifth**. Even here, [one whole row](results.html#r-few-powers)
has vanishing share. A law for the table can miss the very
trajectory we want to understand.
-/

end Collatz.Multiplier
