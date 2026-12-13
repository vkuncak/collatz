import Collatz.Basic

/-!
# Chapter overview

Imagine marking every positive integer with remainder 20 on
division by 27. Call this set the **section** $S$ (`InS`).
Starting at 7, five shortcut steps bring us to the mark 20.
Why focus on these particular numbers? Every positive trajectory
must reach 1 or a mark. It therefore suffices to prove convergence
from the marks, and a cycle avoiding 1 must visit one of them.

From a mark, take at least one step, then stop on reaching 1 or
the next mark. The destination is the **landing** (`landing`).
The number of shortcut steps taken is the **gap** (`gap`).
A decreasing integer (`rank`) proves this search always finishes.
It can increase when we set off again. The search for one landing
therefore tells us nothing yet about how many landings we need.

For example, 47 lands at 182 after six steps. Writing $27k+20$
(`point`) turns this into $F(1)=6$ (`indexStep`). The index 0
stands for both the last mark 20 and the terminal value 1.
Use the version with an explicit exit (`indexStep?`) to distinguish
them. This convention matters when counting visits in Chapter 11.
-/

/-!
# A computable rank for reaching 1 or 20 modulo 27

Take $S$ to be the numbers congruent to 20 modulo 27. Our first goal is
a **hitting theorem**. Starting anywhere positive, a finite number of
shortcut steps suffices to see 1 or a member of $S$. A nontrivial cycle
cannot visit 1. Consequently every such cycle would contain **at least
one** member of $S$. We may choose a representative there, although
other points on the same cycle have different remainders.

A remainder modulo 27 does not determine parity. Both 26 and 53 have
remainder 26, yet $T(26)=13$ and $T(53)=80$. The second answer still has
remainder 26. An argument using only a decreasing label on the 27
remainders would have to label 26 strictly below itself.

The missing information is the number of factors of two in $x+1$,
written $\nu_2(x+1)$ and computed by `twos`. For $x=53$ it is 1.
At 80 it is 0. The next two steps give $40$ and then $20$.

This gives a proof of the hitting property of Monks, Monks, Monks and
Monks, Theorem 6.4. It uses a direct integer decrease, including the
transient residues. The rank may increase when we leave the target.
-/

namespace Collatz

/-- Multiplicity of two for a positive input, extended by zero at zero. -/
def twos (a : Nat) : Nat :=
  if a = 0 then 0 else if a % 2 = 0 then twos (a / 2) + 1 else 0
termination_by a
decreasing_by omega

theorem twos_le (a : Nat) : twos a ≤ a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [twos]
    split
    · omega
    split
    · have := ih (a/2) (by omega)
      omega
    · omega

theorem twos_three (a : Nat) : twos (3*a) = twos a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a
      rfl
    have h3 : 3*a ≠ 0 := by omega
    by_cases he : a % 2 = 0
    · have hd : (3*a)/2 = 3*(a/2) := by omega
      have he' : (3*a)%2 = 0 := by omega
      rw [twos.eq_def (3*a), twos.eq_def a, ite_eq_right h3, ite_eq_right ha, ite_eq_left he', ite_eq_left he,
          hd, ih (a/2) (by omega)]
    · have he' : (3*a)%2 ≠ 0 := by omega
      rw [twos.eq_def (3*a), twos.eq_def a, ite_eq_right h3, ite_eq_right ha, ite_eq_right he', ite_eq_right he]

/-!
## A decreasing integer

For most remainders $a$, multiply $x$ by a positive weight $w_a$ from
the table below. For three remainders, replace the product as follows.

| Remainder | Rank | Reason |
| --- | --- | --- |
| 20 | $0$ | We have arrived. |
| 13 | $1$ | Either parity reaches 20 modulo 27. |
| 26 | $2+\nu_2(x+1)$ | Each odd step consumes one factor of two. |

<details class="proof" markdown="1">
<summary>Proof</summary>

On an odd step, $2(T(x)+1)=3(x+1)$. At remainder 26 this keeps the
remainder fixed and decreases the valuation by one. An even step there
goes to remainder 13. For the other rows, write $x=54q+b$ with
$0\le b<54$ to fix both parity and remainder. For example, from $b=2$
the weighted value changes from $28x$ to $48(x/2)=24x$. Lean checks
the remaining linear inequalities in `rank_drop`. There is no infinite
strictly decreasing sequence of natural numbers.

</details>

The return to $S$ starts a new problem. The rank can increase on the
very next step, which is why this argument stops short of convergence.
-/

/-- Weights for a residue in [0,27). The exceptional three weights give
upper bounds only. The other cases include the incoming transient chain. -/
def weight : Nat → Nat
  | 1 | 7 | 19 | 25 => 48
  | 2 | 11 | 14 | 23 => 28
  | 4 | 8 | 17 | 22 => 16
  | 5 | 10 | 16 => 64
  | 13 | 20 | 26 => 4
  | _ => 128

/-- The odd self-loop at residue 26 consumes exactly one factor of two
from x+1. An even input there goes to 13, then to the target. -/
def rank (x : Nat) : Nat :=
  if x % 27 = 20 then 0 else
  if x % 27 = 13 then 1 else
  if x % 27 = 26 then twos (x+1) + 2 else weight (x%27) * x

theorem rank_le {x : Nat} (hx : 0 < x) : rank x ≤ weight (x%27) * x := by
  unfold rank
  split
  · exact Nat.zero_le _
  split
  · rename_i h
    rw [h, show weight 13 = 4 from rfl]
    omega
  split
  · rename_i h
    rw [h, show weight 26 = 4 from rfl]
    have := twos_le (x+1)
    omega
  exact Nat.le_refl _

/-!
## A single bound for all starts

The table of weights (`Collatz.weight`) has largest entry 128.
Even the special rule at residue 26 fits under its entry by
(`Collatz.rank_le`). Consequently $128x$ steps always suffice
to find 1 or a mark from a positive $x$, once we prove the
rank decreases at every other input. This is the numerical
bound in report 64.1. It pays for one search only.
-/

/-- The uniform linear bound in the first-visit theorem. -/
theorem rank_linear {x : Nat} (hx : 0 < x) : rank x ≤ 128*x := by
  have cap (r : Nat) : weight r ≤ 128 := by
    unfold weight
    split <;> decide
  exact Nat.le_trans (rank_le hx) (Nat.mul_le_mul_right x (cap (x%27)))

/-- Parity and the residue of the image are both determined modulo 54. -/
theorem step_mod (x : Nat) : T x % 27 = T (x%54) % 27 := by
  unfold T
  split <;> split <;> omega

/-- The entire finite edge certificate is checked by reduction in the kernel. -/
theorem edges : ∀ i : Fin 54,
    i.val % 27 ≠ 20 → i.val % 27 ≠ 13 → i.val % 27 ≠ 26 →
    (if i.val % 2 = 0 then weight (T i.val % 27) < 2 * weight (i.val % 27)
     else 5 * weight (T i.val % 27) < 3 * weight (i.val % 27)) := by
  decide

theorem weighted_drop {x : Nat} (hx : 1 < x)
    (hs : x%27 ≠ 20) (h13 : x%27 ≠ 13) (h26 : x%27 ≠ 26) :
    weight (T x % 27) * T x < weight (x%27) * x := by
  have e := edges ⟨x%54, Nat.mod_lt x (by decide)⟩
  change (x%54)%27 ≠ 20 → (x%54)%27 ≠ 13 → (x%54)%27 ≠ 26 →
    (if (x%54)%2 = 0 then weight (T (x%54)%27) < 2 * weight ((x%54)%27)
     else 5 * weight (T (x%54)%27) < 3 * weight ((x%54)%27)) at e
  rw [← step_mod, show x%54%27 = x%27 by omega, show x%54%2 = x%2 by omega] at e
  specialize e hs h13 h26
  by_cases he : x%2 = 0
  · rw [ite_eq_left he] at e
    have m := Nat.mul_lt_mul_of_pos_right e (show 0 < x by omega)
    have h : 2 * T x = x := by rw [T, ite_eq_left he]; omega
    have eq : 2 * (weight (T x%27) * T x) = weight (T x%27) * x := by
      rw [Nat.mul_left_comm, h]
    rw [Nat.mul_assoc] at m
    omega
  · rw [ite_eq_right he] at e
    have m := Nat.mul_lt_mul_of_pos_right e (show 0 < x by omega)
    have h : 3 * T x ≤ 5 * x := by rw [T, ite_eq_right he]; omega
    have bound := Nat.mul_le_mul_left (weight (T x%27)) h
    rw [Nat.mul_left_comm, Nat.mul_left_comm (weight (T x%27)) 5] at bound
    rw [Nat.mul_assoc, Nat.mul_assoc] at m
    omega

/-- Every step from a positive input outside {1} ∪ S strictly decreases rank. -/
theorem rank_drop {x : Nat} (hx : 0 < x) (h1 : x ≠ 1) (hs : ¬ InS x) :
    rank (T x) < rank x := by
  unfold InS at hs
  by_cases h13 : x%27 = 13
  · have h : T x % 27 = 20 := by unfold T; split <;> omega
    simp [rank, h, h13]
  by_cases h26 : x%27 = 26
  · by_cases he : x%2 = 0
    · have h : T x % 27 = 13 := by rw [T, ite_eq_left he]; omega
      simp [rank,h,h26]
    · have h : T x % 27 = 26 := by rw [T, ite_eq_right he]; omega
      have hnext : T x + 1 = 3*((x+1)/2) := by rw [T, ite_eq_right he]; omega
      have v : twos (x+1) = twos ((x+1)/2) + 1 := by
        rw [twos.eq_def (x+1), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [rank,h,h26,show (26:Nat) ≠ 20 by decide,show (26:Nat) ≠ 13 by decide,
        ite_false, ite_true,hnext,twos_three]
      omega
  have h := weighted_drop (x:=x) (by omega) hs h13 h26
  exact Nat.lt_of_le_of_lt (rank_le (T_pos hx)) (by simpa [rank,hs,h13,h26] using h)

end Collatz
