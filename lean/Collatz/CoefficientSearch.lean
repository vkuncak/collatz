import Collatz.WordComparison
import Collatz.SearchLab

/-!
# The first coefficient crossing

Terras asks whether two first times always agree for $x\ge2$.
The first is the stopping time of this chapter, the first
$i$ with $T^i x<x$. The second is the **coefficient stopping
time**, the first $i$ with $3^{h_i}<2^i$, where $h_i$ counts
odd inputs. This is a test on the parity word. We use bounded
searches so that both answers are defined without assuming
termination. Agreement includes returning `none` together.

Suppose the start is at least the floor in a certified range
(`WordComparison.Accurate`). Before a first drop every state
is at least the start. If the current state is still that large,
the coefficient must still exceed one by the order comparison.
If this is the first actual drop, even ignoring the added ones
the multiplier must be below one. Thus the searches agree
at every allowed horizon. After the first drop, the original
floor may fail and later comparisons may disagree.
-/

namespace Collatz.WordComparison

open Lesson

/-- First time up to $b$ with a contracting multiplier, including equality in the time budget. -/
def coefficientDrop? (x b : Nat) :=
  first? (fun i => decide (3^oddCount i x < 2^i)) b

/-- Equality at every budget for this start, including failure to find either time. -/
def Agrees (x : Nat) : Prop := ∀ b, dropTime? x b = coefficientDrop? x b

theorem drops {x t : Nat} (lt : walk t x < x) : 3^oddCount t x < 2^t := by
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (TwoSided.backward t x)
    (Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos t)))

theorem Accurate.next {N L x t : Nat} (ok : Accurate N L) (large : N ≤ x)
    (time : t ≤ L) (prior : ∀ i, i < t → x ≤ walk i x) :
    walk t x < x ↔ 3^oddCount t x < 2^t := by
  refine ⟨drops,fun gap => ?_⟩
  have ht : 0 < t := by
    cases t with
    | zero => simp [oddCount] at gap
    | succ t => omega
  apply Nat.lt_of_not_ge
  intro stays
  have high : BandRecord.Floor N t x := by
    intro i lt _
    by_cases last : i+1=t
    · rw [last]; exact Nat.le_trans large stays
    exact Nat.le_trans large (prior _ (by omega))
  rcases ok.comparison ht time high with a|a <;> omega

theorem Accurate.search {N L x b : Nat} (ok : Accurate N L)
    (large : N ≤ x) (le : b ≤ L) : dropTime? x b = coefficientDrop? x b := by
  induction b with
  | zero => simp [dropTime?,coefficientDrop?,first?,walk,orbit,oddCount]
  | succ b ih =>
    specialize ih (by omega)
    unfold dropTime? coefficientDrop? at ih ⊢
    rw [first?,first?,← ih]
    cases e : first? (fun i => decide (walk i x < x)) b with
    | some v => rfl
    | none =>
      have p := first_spec (fun i => decide (walk i x < x)) b
      rw [e] at p
      have st : ∀ i, i < b+1 → x ≤ walk i x :=
        fun i lt => by simpa using p i (by omega)
      simp only [decide_eq_true_eq,ok.next large le st]

theorem seven_later :
    dropTime? 7 8 = some 7 ∧ coefficientDrop? 7 8 = some 7 ∧
    walk 8 7=8 ∧ 3^oddCount 8 7 < 2^8 := by decide

end Collatz.WordComparison
