import Collatz.FourGroups

/-!
# Can a clever rule do better?

Use the **same** height test in every column. Mark $y$
as small when $16^k y^4 < 27^k N^4$, or equivalently
$y<N e^{\gamma k}$. We can see each entry's discovery
column. We get one yes or no answer per column and pay
the sum of the values we misclassify (`FirstRows.voteLoss`).

With $N=16$, $t=4$ and $k=2$ the first column after the
starts adds $17,20,23$. Answer yes and pay 23. Answer no
and pay 37. The next column adds $26,35$, so answering no
is free. The same holds for columns three and four. The
best rule costs **23**. Saying yes through column two costs
**84**. That seems a considerable advantage.

The best answer for each column (`FirstRows.cheaper`) can
be computed entirely with integers. No search over sets of
columns is needed.
-/

namespace Collatz.FirstRows

def voteLoss (N k j : Nat) (v : Bool) :=
  ((layer T N j).filter fun y => atStep N k y != v).sum

def cheaper (N k j : Nat) :=
  decide (voteLoss N k j true ≤ voteLoss N k j false)

def voteTotal (N k : Nat) (v : Nat → Bool) : Nat → Nat
  | 0 => voteLoss N k 0 (v 0)
  | t+1 => voteTotal N k v t + voteLoss N k (t+1) (v (t+1))

theorem cheaper_loss (N k j : Nat) (v : Bool) :
    voteLoss N k j (cheaper N k j) ≤ voteLoss N k j v := by
  unfold cheaper
  by_cases h : voteLoss N k j true ≤ voteLoss N k j false
  · cases v <;> simp [h]
  cases v <;> simp [h] <;> omega

theorem cheaper_total (N k : Nat) (v : Nat → Bool) (t : Nat) :
    voteTotal N k (cheaper N k) t ≤ voteTotal N k v t := by
  induction t with
  | zero => exact cheaper_loss ..
  | succ t ih => exact Nat.add_le_add ih (cheaper_loss ..)

theorem price_example :
    voteLoss 16 2 1 true = 23 ∧ voteLoss 16 2 1 false = 37 ∧
    voteTotal 16 2 (cheaper 16 2) 4 = 23 ∧
    voteTotal 16 2 (fun j => decide (j≤2)) 4 = 84 := by
  decide +kernel

/-!
## The advantage shrinks on the natural scale

Let the deadline $t$ grow. Use $N=2^t$ starts, or more
generally $2^t=o(N\sqrt{t+1})$. Let $k/t\to a$ for some
$0<a<1$. Divide the cost by the sum of **all** the distinct
entries to get an error fraction.

**Theorem.** The simple rule “yes through $k$” and the
best possible rule have the **same** leading error fraction
(`CollatzAnalysis.Table.Fits.prediction`).
For either rule,
$$
 \sqrt{t+1}\times\text{error fraction}
 \longrightarrow \frac{\sqrt{2av/\pi}}{\gamma},\qquad
 v=\frac{3(\log 3)^2}{16},\quad
 \gamma=\frac34\log 3-\log 2.
$$

Here is the strategy. The comparison walk's score $S_i$
adds $\log(3/2)$ or $-\log2$ with probabilities $3/4$ and
$1/4$. Its mean and variance at time $i$ are $\gamma i$
and $vi$. In a column of new entries the two possible costs
are approximated by how the walk splits at $\gamma k$.
At its own mean the walk's probability of being above or at
the line tends to one half. Moving the line in the direction
favoring our answer can only decrease our payment. Thus
even a better answer cannot save much near the crossing.
Far from the crossing we already pay very little.

A [lemma on sums](results.html#r-narrow-band) makes that
last argument quantitative. The two probabilities to add
are those of being high too early and low too late. A
[bounded correction](results.html#r-walk-ramp) turns their
sums into a calculation at just two times, $k$ and $t$.
The [two-endpoint formula](results.html#r-endpoint-price)
even works when the fraction $k/t$ has no limit. Stirling's
formula gives the constant above.

## Exercise 13.2

**Statement.** What does the simple rule pay when $k=t$?
Why doesn't the theorem let us substitute $a=1$?

<details class="proof" markdown="1">
<summary>Solution</summary>

The rule accepts every value. Its mistakes are exactly the
entries at least $Ne^{\gamma t}$. There are no late entries
to misclassify. In the interior, both sides of the cutoff
contribute to the main term. At the end only one does. See
[the mean of the high entries](results.html#r-center-height)
for the corresponding calculation.

</details>
-/

end Collatz.FirstRows
