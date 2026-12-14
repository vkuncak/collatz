import Collatz.WinnerWord

/-!
# Which heights carry the sum of squares?

[Chapter 15](Chapter15.html) compared nearby starts. Here
we keep a start only if it survives a comparison with
**every** path to the same endpoint by the deadline.
Look at exactly $n$ steps from $0\le x<2^n$. If two
surviving rows had the same height, one would lose to
the other. Thus the retained heights are different.

How much can be left after such a severe test? Squaring
the heights brings us to a question about biased words.
We first check the distinctness argument on arbitrary
starts, allowing them to be larger than the table.
-/

namespace Collatz.Multiplier

open ResidueProduct

theorem one_per_height {v w n : Nat} (a : ¬Loss v n) (b : ¬Loss w n)
    (e : walk n v=walk n w) : v=w := by
  rw [loss_iff_deadline] at a b
  have h : ¬Wins w n v n := fun c => a ⟨w,n,Nat.le_refl _,e.symm,c⟩
  have g : ¬Wins v n w n := fun c => b ⟨v,n,Nat.le_refl _,e,c⟩
  unfold Wins Prefer at *
  omega

theorem later_rises {v w t n : Nat} (l : t<n) (a : ¬Loss w n)
    (e : walk t v=walk n w) : oddCount t v<oddCount n w := by
  apply Nat.lt_of_not_ge
  exact fun p => Nat.not_le_of_gt l (least_time a e p)

/-!
## A threshold for the share of words that survive

Give each rise weight $p$ and each fall weight $1-p$.
Thus a word with $h$ rises has weight $p^h(1-p)^{n-h}$.
These weights sum to one. We choose a distribution on
**parity words**, without any assumption about the
future of a fixed integer.

Write $W_n(p)$ for the weight of the live words
(`Multiplier.Live`) of length $n$. It decreases with
$n$ since a rejection persists. The [threshold theorem](results.html#r-win-threshold)
in the Mathlib development says that
$$
 \lim_{n\to\infty} W_n(p)>0
 \quad\Longleftrightarrow\quad
 p>\log_3 2 \quad(0<p<1).
$$

One way to see where the threshold comes from is to
track $D=\log_2 q$. A rise adds $\log_2 3-1$ and a fall
subtracts 1. The mean step $p\log_2 3-1$ changes sign
exactly there. Every live word has to stay at or above
zero. The hard part is proving that with positive mean,
even the comparison against all rivals leaves a positive
share.

The [packing argument](results.html#r-word-packing)
uses the split from the preceding lesson. With positive
mean, long prefixes usually have large score. A long
discarded prefix of small score therefore costs little
total probability. A prefix of large score requires
a large saving $g$, so it costs little because of
the factor $[2(1-p)]^g$. Summing over all deadlines
converts this comparison into a lower bound at every
deadline. See the [proof in sequences](results.html#r-fading)
for this last step.

## Why the exponent two selects nine chances in ten

Let $Y$ be the height reached by the least binary start
for a word with $h$ rises and put $R=Y/3^h$. We know
$0\le R<1$. Write
$$
 \frac{Y^2}{10^n} =
 \left(\frac9{10}\right)^h
 \left(\frac1{10}\right)^{n-h} R^2.
$$
Thus $p=9/10$ is the right bias for the square.
The [endpoint distribution](results.html#r-win-limit)
remains uniform on the unit interval in the limit
after retaining the surviving words with this bias.
First stop testing after a fixed number of steps. Each
passing prefix has a uniform limiting distribution of
$R$ under further extension. Then let the fixed number
grow. The extra rejection probability tends to zero.

A uniform variable on the unit interval has mean square
$1/3$. This factor occurs in both sums and cancels.
Consequently the [limiting fraction](results.html#r-winning-squares)
of the full sum of squares carried by the retained
heights is exactly $\lim_n W_n(9/10)$, and it exceeds
$1/80$. This conclusion is unconditional.

## Exercise 19.6

**Statement.** If the same height survives in
two different columns, what must happen to the
number of rises?

<details class="proof" markdown="1">
<summary>Solution</summary>

It must be strictly larger at
the later time (`Multiplier.later_rises`). Otherwise
the earlier arrival would have a larger multiplier,
rejecting the later path. Distinctness applies within
one column.

</details>

**Open question.** Can the limiting fraction of the
sum of squares be computed with an effective error
bound tending to zero? The finite probabilities
approach it from above. A positive lower bound alone
gives no rate for that convergence.
-/

end Collatz.Multiplier
