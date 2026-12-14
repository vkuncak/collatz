import CollatzAnalysis.CountLeading

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# The leading term of the shortfall

For d=b+4 falls subtract the distinct count from
1 + choose (h+d-1) d. A forward difference reduces
the fall budget by one, up to a correction of much
smaller degree. The four-fall difference survives
throughout, with value one.
-/

def shortfall (b h : ℕ) : ℚ := deficitCount (b+3) h

def excess (b h : ℕ) : ℚ := ((overlap (b+4) h).card:ℚ) - 1

theorem shortfall_rule (b h : ℕ) :
    shortfall (b+1) (h+1) - shortfall (b+1) h = shortfall b (h+1) + excess b h := by
  have p : (deficitCount (b+4) (h+1):ℚ) + 1 =
      deficitCount (b+4) h + (deficitCount (b+3) (h+1):ℚ) + (overlap (b+4) h).card := by
    exact_mod_cast deficit_recurrence (b+3) h
  unfold shortfall excess
  rw [show b+1+3=b+4 by omega]
  linarith

theorem rise_difference (b e h : ℕ) :
    diff (e+1) (shortfall (b+1)) h =
      diff e (shortfall b) (h+1) + diff e (excess b) h := by
  induction e generalizing h with
  | zero => exact shortfall_rule b h
  | succ e ih =>
    rw [diff_step (e+1),ih,ih,diff_step e,diff_step e]
    ring

theorem excess_zero {b e h : ℕ} (u : threshold (b+5)≤h) (r : (b+3)/4<e) :
    diff e (excess b) h=0 := by
  obtain ⟨P,g,_,p⟩ := intersection_degree (b+3)
  have f : ∀ n : ℕ, (P-1).eval (n:ℚ)=excess b (threshold (b+5)+n) := by
    intro n
    rw [Polynomial.eval_sub,Polynomial.eval_one,p]
    rfl
  refine diff_beyond f ?_ u
  apply lt_of_le_of_lt (Polynomial.natDegree_sub_le ..)
  simpa [g] using r

theorem shortfall_diff {b h : ℕ} (u : threshold (b+4) ≤ h) :
    diff (b+1) (shortfall b) h=1 := by
  induction b generalizing h with
  | zero =>
    have : 2≤h := (show 2≤threshold (0+4) by decide).trans u
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le this
    rw [add_comm] at e
    subst h
    rw [diff_step,diff_zero,shortfall,shortfall,show n+2+1=n+1+2 by omega,
      fourth_shortfall,fourth_shortfall]
    push_cast
    ring
  | succ b ih =>
    have l : threshold (b+4)≤h+1 :=
      (threshold_mono (Nat.le_succ (b+4))).trans (u.trans (Nat.le_succ h))
    rw [rise_difference,ih l,excess_zero u (by omega),add_zero]

theorem shortfall_polynomial (b : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree=b+1 ∧
      P.leadingCoeff=1/((b+1).factorial:ℚ) ∧
      ∀ n : ℕ, P.eval (n:ℚ)=shortfall b (threshold (b+4)+n) :=
  leading_from_diff one_ne_zero fun _ u => shortfall_diff u

end

end CollatzAnalysis.Collisions
