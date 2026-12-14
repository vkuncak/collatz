import Collatz.ProfileSums

/-!
# The constant left after subtracting the slope

For squares the last columns dominate. What if we add the
heights themselves, giving each different height one vote
equal to its value (`FirstRows.votes` with power one)?
Now $\eta_1=1$. Every late column in the model contributes
about the same $J_1$. This is the [slope from Chapter 13](results.html#r-new-layer),
$$
 J_1=\gamma K,\qquad \gamma=\tfrac34\log3-\log2 .
$$
Here $K$ measures the tail of the inverse profile
(`CollatzAnalysis.Visits.E`). The [equality](results.html#r-slope-identity)
links a question about very high entries to a mean over words.

There is a second term. Add the excess $a_1(i)-J_1$ for
each column $i\ge0$. It is nonnegative and decays at least
geometrically. The sum is a finite constant $B$
(`CollatzAnalysis.Survival.intercept`). The
[intercept theorem](results.html#r-sum-intercept) gives
$$
 \frac{W_1(N,n)}{N^2}=(n+1)J_1+B+o(1).
$$
We use $n+1$ because time zero counts. Even the **absolute**
difference between two such normalized totals tends to zero
at the same depth, for any cutoffs $N\ge c2^n$ with a fixed
$c>0$. This precision would be lost if we divided by $n$ first.
-/

namespace Collatz.Multiplier

open FirstRows

def profileSquares (n : Nat) :=
  ((List.range (3^n)).map (fun y => (profile n y)^2)).sum

theorem small_moments :
    (List.range 4).map profileSquares=[1,17,249,3444] ∧
    (List.range 4).map (fun n => votes (2^n) n 1)=[0,3,19,90] := by
  decide +kernel

/-!
## Exercise 22.4

**Statement.** The profile sum $A_1(n)$ is
`Multiplier.profileSquares` divided by $2\cdot12^n$.
Use the values through $n=2$ to bound $B$ from below.
Why can we use the model even though the first table has
just one row and its only entry is zero?

<details class="proof" markdown="1">
<summary>Solution</summary>

The model sums are $1/2,17/24,83/96$. Their successive
contributions are $1/2,5/24,5/32$, so $J_1\le5/32$.
The first three excesses alone therefore sum to at least
$83/96-3\cdot5/32=19/48$. The later excesses are
nonnegative. The finite model defines $B$ exactly as a
series. Only the assertion that $B$ describes actual tables
requires a limiting argument.

</details>
-/

theorem two_step_lower :
    profileSquares 2*96=83*(2*12^2) ∧
    profileSquares 1*24=17*(2*12) ∧
    83-4*17=3*5 ∧ 83-3*(3*5)=2*19 := by
  decide +kernel

/-!
## A clock for the intercept

Draw bits with rise probability $3/4$. Choose a single
uniform mark in $[0,1]$. At time $i$ shade $[0,b_i^2)$
where $b_i$ is the earlier ratio (`CollatzAnalysis.Survival.barrier`).
The shaded interval only grows. Stop the first time it
covers the mark. Some marks are never reached.

At time $i$ the probability of still waiting is $2a_1(i)$.
Subtract the probability $2J_1$ of waiting forever. Summing
the remaining probabilities counts each finite date once
for every step spent waiting. So **twice the intercept**
is the [sum of the finite dates weighted by their probabilities](results.html#r-rejection-date).
A mark that waits forever contributes zero to this sum.
A mark can be covered even while the word still wins.

## What if each height has less weight?

Take $0<s<1$. Now $\eta_s<1$, and the normalized sum
tends to a finite positive number $C_s$ even if $J_s=0$.
Look at the difference from $C_s$ on the much smaller
scale of the last column. The [missing tail](results.html#r-omitted-tail)
has limiting coefficient $\eta_s J_s/(1-\eta_s)$.
Thus the threshold near $0.4881$ decides when that
coefficient is positive. The transition at one determines
whether the total stays bounded, grows linearly, or grows
geometrically after division by $N^{s+1}$.

**Open question** At the smaller threshold, what is the
first nonzero term in this difference for $N=2^n$?
-/

end Collatz.Multiplier
