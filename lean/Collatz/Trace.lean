import Collatz.Basic

/-!
# Reading a finite trajectory

On paper we draw an arrow for each step. A list stores the same experiment.
The leftmost entry is the initial value and each new arrow contributes **one
more** entry. For instance, seven steps give

$$
7 \to 11 \to 17 \to 26 \to 13 \to 20 \to 10 \to 5 .
$$

The first few increases can be misleading. By time seven the value has
fallen below its start. Later we will search for the first such time.

To try another experiment, open this file in Lean and put
`#eval trajectory 19 10` after the definition. The arguments are the
starting value and the number of arrows, in that order.
-/

namespace Collatz.Lesson

/-- The list from $x$ through the value after $t$ shortcut steps, including both ends. -/
def trajectory (x : Nat) : Nat → List Nat
  | 0 => [x]
  | t+1 => x :: trajectory (T x) t

theorem seven : trajectory 7 7 = [7, 11, 17, 26, 13, 20, 10, 5] := by decide

theorem trajectory_length (x t : Nat) : (trajectory x t).length = t+1 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [trajectory, ih]

/-!
## What has the list checked?

A number $y$ occurs in this list exactly when it is reached at some time
$i$ with $0 \le i \le t$. This small equivalence lets us translate a result of
a list computation into the mathematical language of orbits.

<details class="proof" markdown="1">
<summary>Proof</summary>

With no arrows the only possible time is zero. Otherwise split the list
into its head $x$ and its tail starting at $T(x)$. The head corresponds to
time zero. Time $i$ in the tail corresponds to time $i+1$ in the original
walk. Induction works because we prove the claim for **every** start at
each length, so we can use it at $T(x)$.

</details>
-/

/-- List membership is equivalent to hitting the value by the given time. -/
theorem mem_trajectory (x t y : Nat) :
    y ∈ trajectory x t ↔ ∃ i ≤ t, walk i x = y := by
  induction t generalizing x with
  | zero => simp [trajectory, walk, orbit, eq_comm]
  | succ t ih =>
    rw [trajectory, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, e⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨i+1, Nat.succ_le_succ hi, e⟩
    · rintro ⟨_ | i, hi, e⟩
      · exact Or.inl e.symm
      · exact Or.inr ⟨i, Nat.le_of_succ_le_succ hi, e⟩

/-!
## Exercise 1.1

**Statement.** If we multiply a starting value $x$ by $2^r$, how many
shortcut steps suffice to get back to $x$? Does $x$ have to be odd?

<details class="proof" markdown="1">
<summary>Solution</summary>

Exactly $r$ steps work, even when $x$ is even. As long as a factor of two
remains, the even branch divides it out. At $r=0$ we are already at $x$.
Try $x=7$ and $r=3$ to add three arrows to the left of our example.

</details>
-/

/-- A power of two prepends the corresponding number of halving steps. -/
theorem remove_twos (r x : Nat) : walk r (2^r * x) = x := by
  induction r with
  | zero => simp [walk, orbit]
  | succ r ih =>
    have h (y : Nat) : T (2*y) = y := by simp [T]
    rw [Nat.pow_succ', Nat.mul_assoc, show walk (r+1) (2*(2^r*x)) =
      walk r (T (2*(2^r*x))) from rfl, h, ih]

end Collatz.Lesson
