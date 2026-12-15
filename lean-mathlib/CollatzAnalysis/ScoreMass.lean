import Collatz.ScoreTree
import CollatzAnalysis.Gelfond.Basic

/-!
# The sum of survivor fractions

Two lift choices extend each binary word. A living word of
positive score loses at least one unit of expected weight at
the next level. Everything here is a count of residues. No
assumption on how one particular trajectory is distributed
over these residues is made.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

def total (f : ℕ → ℕ) (m : ℕ) := ∑ x ∈ range (2^m), charge f m x

def pool (m : ℕ) := (range (2^m)).filter (live m)

theorem total_branch (f : ℕ → ℕ) (m : ℕ) :
    total f (m+1) = total (branch f) m := by
  unfold total
  rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [Nat.add_comm (2^m),lifts]

theorem spread (k m : ℕ) : total fuel (m+k) = total (tree k) m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [show m+(k+1)=m+1+k by omega, ih, total_branch, tree_succ]

theorem total_tree (m : ℕ) : total fuel m = tree m 0 := by
  have r := spread m 0
  rw [Nat.zero_add] at r
  rw [r,total,pow_zero,sum_range_one,charge,ite_eq_left (start 0).1,(start 0).2]

theorem loss {m : ℕ} (p : 0 < m) :
    tree (m+1) 0 + 2 * #(pool m) ≤ 2*tree m 0 := by
  have e : #(pool m) = ∑ x ∈ range (2^m), if live m x then 1 else 0 := by
    simp [pool]
  rw [e,← total_tree,← total_tree,total_branch,total,total,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases a : live m x
  · have h := a m (by omega) p
    simpa only [charge,a,↓reduceIte,mul_one] using
      balance (show 0 < points m x from Nat.sub_pos_of_lt h)
  simp [charge,a]

noncomputable def allowance (m : ℕ) := (tree m 0:ℝ) / 2^m

noncomputable def share (m : ℕ) := (#(pool m):ℝ) / 2^m

theorem next {m : ℕ} (p : 0 < m) : share m + allowance (m+1) ≤ allowance m := by
  have d : (tree (m+1) 0:ℝ) + 2*#(pool m) ≤ 2*tree m 0 := by exact_mod_cast loss p
  unfold share allowance
  rw [pow_succ]
  field_simp
  linarith only [d]

theorem future {m : ℕ} (p : 0 < m) (n : ℕ) :
    ∑ i ∈ range n, share (m+i) ≤ allowance m := by
  induction n generalizing m with
  | zero => simp [allowance]; positivity
  | succ n ih =>
    rw [sum_range_succ',Nat.add_zero]
    have v := ih (show 0 < m+1 by omega)
    simp only [← Nat.add_assoc,Nat.add_right_comm m _ 1] at *
    linarith only [v,next p]

end CollatzAnalysis.ScoreBound
