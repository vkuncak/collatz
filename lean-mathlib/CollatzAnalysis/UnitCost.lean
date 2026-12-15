import CollatzAnalysis.UnitArc

/-!
# Saving a full log budget for the low part

On a simple high path the reciprocal cost of the odd inputs
alone is below two. After dividing by three this leaves
one third of a natural logarithmic unit for the rest.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Score

theorem below_two {x t : ℕ} (hi : ∀ i < t, 2^32 ≤ walk i x) (sp : BandRecord.Simple t x) :
    path odd t x < 2 := by
  by_cases z : t=0
  · simp [z,path]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  have h : 2^31 ≤ walk (u+1) x := by
    have lo := hi u (by omega)
    rw [show walk (u+1) x = T (walk u x) from orbit_succ T _ _]
    unfold T
    split <;> omega
  have s : weight (walk (u+1) x) ≤ 1/2^31 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  have a := unit_path hi sp
  have r : allowance 28 < 553/1000 := by rw [allowance,tree28];norm_num
  linarith only [s,nonneg x,a,r,payment_sum hi]

end CollatzAnalysis.ScoreBound
