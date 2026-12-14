import Collatz.WinningRows

/-!
# Waiting for the first loss

A winning word can lose at the next step, but a loss
persists (`Multiplier.rejected_later`). Define $\tau$ as
the first time that a competitor wins. If this never
happens, set $\tau=\infty$. Computations can use a deadline
$n$ and return $\min(\tau,n)$ instead (`Multiplier.waitLoss`).
Count one unit for each time $i<n$ when the row is still
winning.

For example, start at $15$. Its first four steps are rises
and the next two are falls. The path first loses at six,
when it arrives at $20$. A rival from $7$ got there in
five steps with the same number of rises. The longer
path still has positive score.
-/

namespace Collatz.Multiplier

def waitLoss (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => waitLoss x n + if rejected x n then 0 else 1

theorem waitLoss_le (x n : Nat) : waitLoss x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [waitLoss];split <;> omega

theorem waitLoss_gt {x i n : Nat} :
    i < waitLoss x n ↔ i<n ∧ ¬rejected x i := by
  induction n generalizing i with
  | zero => simp [waitLoss]
  | succ n ih =>
    rw [waitLoss]
    by_cases h : rejected x n
    · rw [ite_eq_left h,Nat.add_zero,ih]
      exact ⟨fun ⟨a,b⟩ => ⟨by omega,b⟩,
        fun ⟨a,b⟩ => ⟨by have : i≠n := fun e => b (e.symm ▸ h);omega,b⟩⟩
    rw [ite_eq_right h]
    have e : waitLoss x n=n := by
      apply Nat.le_antisymm (waitLoss_le _ _)
      apply Nat.le_of_not_gt
      intro a
      have : waitLoss x n<waitLoss x n := (ih (i:=waitLoss x n)).mpr
        ⟨a,fun b => h (rejected_later b (Nat.le_of_lt a))⟩
      omega
    rw [e]
    exact ⟨fun a => ⟨a,fun b => h (rejected_later b (by omega))⟩,And.left⟩

theorem waitLoss_fifteen : waitLoss 15 7=6 := by decide +kernel

/-!
## The chance of waiting much longer

Use independent rises of probability $\alpha=\log_3 2$.
We have $\Pr(\tau>n)=W_n(\alpha)$. Write $v=\log_2 3-1$.
The [exact survival theorem](results.html#r-critical-constant)
(`CollatzAnalysis.Survival.critical_exact`) says
$$
 \sqrt n\, W_n(\alpha) \longrightarrow
 c=\frac{\Lambda}{\sqrt{\pi v/2}}>0 .
$$
If a row still wins at $n$, its conditional probability
of still winning at $\lfloor an\rfloor$, for fixed
$a\ge1$, thus tends to $1/\sqrt a$. For example, **half**
the surviving probability at $n$ will remain at $4n$ in the
limit. See [the result on the loss clock](results.html#r-wait-multiple).

## Exercise 20.2

**Statement.** The probability of a first loss at some
finite time is one. Does that give a finite mean waiting time?

<details class="proof" markdown="1">
<summary>Solution</summary>

No. We count one for every step before the first loss.
Thus the mean of `Multiplier.waitLoss` at deadline $n$
is $\sum_{j<n} W_j$. It grows like $2c\sqrt n$.
The rows still winning contribute $nW_n\sim c\sqrt n$.
The rows that have already lost supply the other half
to leading order. The mean is infinite even if we
only count losses actually seen and then send the deadline
to infinity. See [the proof](results.html#r-wait-mean).

</details>

## Where does the constant come from?

The previous lesson gave two estimates. To obtain an
actual limit, replace $1+S$ by the bounded quantity
$$
 f_r(1+S),\qquad f_r(x)=\frac{1-e^{-rx}}r
 \quad(r>0).
$$
For nonnegative $x$ this is at most $x$ and tends to
$x$ as $r$ decreases to zero. So the total cost of any
group of rejected children can only go down. This is why
the comparison with rivals still enters the answer through
the **same** limit $\Lambda$.

If $X$ is one increment of the score, put
$q=1/\mathbb E e^{-rX}$. Before a rejection the expected
exponential changes by a factor $1/q$ at every step.
Multiply by $q$ to restore its old value. Summing the
remaining terms gives the [power series estimate](results.html#r-critical-series)
$$
 \sqrt{1-q}\sum_{j\ge0}q^j W_j
 \longrightarrow \Lambda\sqrt{2/v}
 \quad(q\uparrow1).
$$

The [sequence theorem](results.html#r-root-tauberian)
passes from that average to one time. Here is the
idea. At $q=e^{-a/n}$ a power $q^j$ becomes a function
of $j/n$. Taking different positive integers $a$ lets
us test any polynomial in $t=e^{-j/n}$ with zero
constant term. The Gaussian integral reproduces these
tests by setting $t=e^{-x^2}$ and integrating over $x$.
The cutoff $j<n$ becomes $-1<x<1$. This yields the
asymptotic for the partial sums. Finally, the graph
of these sums has decreasing slopes $W_j$. Secants
just before and after $n$ determine the limiting slope
after rescaling. The optional Mathlib project proves
all these steps.
-/

end Collatz.Multiplier
