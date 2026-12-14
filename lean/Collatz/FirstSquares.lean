import Collatz.DueCopies
import Collatz.PowerSample

/-!
# From copies to a limit for the whole last column

At 40 starts and four steps the two new heights contribute
$67^2+161^2=30410$ to the sum of squares. We can recover this
as the difference of the two totals (`FirstRows.votes`).
We want to know which part of this observation persists
as both the row count $N$ and the time $n$ grow.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct

theorem new_squares :
    votes 40 4 2 - votes 40 3 2 = 30410 ∧ 67^2+161^2=30410 := by
  decide +kernel

/-!
## A power changes the weights of the words

Write $R=N/2^n$. A winning word with $h$ rises gives copies
at heights $Y+Hj$ with $H=3^h$. Put $v=Y/H$ and $b=B/H$,
using the previous multiplier $B$ in the last section.
For a losing word put $b=1$. Our interval becomes
$$
          b\le u_j=\frac{v+j}{R}<1.
$$
Each retained height equals $R H u_j$. Giving it weight
$(R H u_j)^s$ produces the factor $3^{sh}$ on its word.
Over all words the sum of these factors is $(1+3^s)^n$.
Consequently, after normalization, a rise has probability
$3^s/(1+3^s)$ at each step, independently.

Consider the average over those words of the grid sum
$R^{-1}\sum_{b\le u_j<1}u_j^s$. The
[grid identity](results.html#r-copy-grid) makes this
exactly the sum of powers of the predicted discoveries
divided by $R^{s+1}(1+3^s)^n$. In the example $s=2$ and
$R=5/2$, so the normalized answer is $30410/156250$.

Why does the grid become an integral even if we always have
just **one** point per word? Read an initial part of the word
to estimate $b$. With high probability this ratio no longer
changes. The remaining letters make the shift $v$ nearly
uniform, even with the initial part fixed. A uniform shift
fills in the gaps between the points. The
[error estimate](results.html#r-grid-error) uses only two cuts,
at the lower and upper ends of the retained interval.
-/

/-!
## Exercise 22.2

**Statement.** Replace the shifted grid with the integral
$\int_b^1u^s\,du=(1-b^{s+1})/(1+s)$. What is the mean
for $n=4$, $s=2$? Use the three lines in the previous
exercise. The word weights are $H^2/10000$. A line
contributes $(H^2-B^3/H)/30000$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The following computation clears all denominators by
multiplying the numerator by 81, a multiple of every $H$.
The answer is $5347/30000$. This is an approximation to
the limiting constant. Even for a word that makes no actual
discovery in the 40 rows, the integral can be positive.

</details>
-/

theorem three_intervals :
    (81*27^2-3*18^3)+(81*27^2-3*24^3)+(81*81^2-54^3) = 81*5347 ∧
      81*27^2 ≥ 3*24^3 ∧ 81*81^2 ≥ 54^3 := by
  decide +kernel

/-!
## The answer for every positive power

Let $D_s(N,n)$ be the sum of $y^s$ over the distinct heights
first seen at step $n$ (`CollatzAnalysis.Survival.discovery`).
The [discovery theorem](results.html#r-discovery-mean) gives
$$
    \frac{D_s(N,n)}{N^{s+1}\eta_s^n}\longrightarrow J_s,
    \qquad \eta_s=\frac{1+3^s}{2^{s+1}}.
$$
Take $s>0$ fixed and any $N\ge c2^n$ with $c>0$ fixed.
The constant $J_s$ is the limit of the integral averages
in Exercise 22.2 (`CollatzAnalysis.Survival.firstMean`).
They decrease towards it. Above the
[winning threshold](results.html#r-power-threshold)
the limit is positive and these averages have exponentially
small error. At and below the threshold the limit is zero.
The proof includes the errors from the last few rows
in [Chapter 21](Chapter21.html).

For squares and $N=2^n$ this settles the contribution of
new heights on the $10^n$ scale. The [earlier whole-table
argument](results.html#r-power-limit) also considers every
preceding column. One more distinction matters. A positive
share of the weight concerns many starts at each time. To
decide convergence we have to follow the **same** starting
integer as time changes.
-/

end Collatz.Multiplier
