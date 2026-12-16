import CollatzAnalysis.StreamQuota

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# Refinement can only decrease the mass

Refine one binary digit or one ternary digit at a time.
On the underlying periodic table these are different
partitions. Both are compatible with the weights.
-/

variable {z : ℝ} {d r x : ℕ}

theorem entry_le (p : 0<z) (d r x : ℕ) : entry z d r x≤coin z d r x := by
  unfold entry
  split
  · exact le_rfl
  exact (coin_pos p ..).le

theorem binary_sum (p : 0<z) (d r x : ℕ) :
    coin z (d+1) r x+coin z (d+1) r (x+stride d r)=coin z d r x := by
  unfold coin
  rcases count_pair x d r with ⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b,pow_succ,pow_succ] <;> field_simp
  ring

theorem ternary_sum (z : ℝ) (d r x : ℕ) :
    coin z d (r+1) x+coin z d (r+1) (x+stride d r)+
    coin z d (r+1) (x+stride d r+stride d r)=coin z d r x := by
  unfold coin
  rw [(move_target (x+_) ..).2,(move_target x ..).2,pow_succ]
  ring

theorem bit_le (p : 0<z) (d r x : ℕ) :
    entry z (d+1) r x+entry z (d+1) r (x+stride d r)≤entry z d r x := by
  by_cases a : ¬byRises d r x
  · rw [entry.eq_def z d r x,ite_eq_left a,← binary_sum p]
    exact add_le_add (entry_le p ..) (entry_le p ..)
  have b : ¬¬byRises (d+1) r x := fun q => a (restrict q d.le_succ le_rfl)
  have g : ¬¬byRises (d+1) r (x+stride d r) := fun q => a (earlier q)
  simp only [entry,ite_eq_right a,ite_eq_right b,ite_eq_right g,add_zero,le_refl]

theorem trit_le (p : 0<z) (d r x : ℕ) :
    entry z d (r+1) x+entry z d (r+1) (x+stride d r)+
    entry z d (r+1) (x+stride d r+stride d r)≤entry z d r x := by
  by_cases a : ¬byRises d r x
  · rw [entry.eq_def z d r x,ite_eq_left a,← ternary_sum]
    exact add_le_add (add_le_add (entry_le p ..) (entry_le p ..)) (entry_le p ..)
  have b : ¬¬byRises d (r+1) x := fun q => a (restrict q le_rfl r.le_succ)
  have g : ¬¬byRises d (r+1) (x+stride d r) := fun q => a (one_trit q)
  have j : ¬¬byRises d (r+1) (x+stride d r+stride d r) :=
    fun q => a fun m => one_trit q ((rise_period ..).mpr m)
  simp only [entry,ite_eq_right a,ite_eq_right b,ite_eq_right g,ite_eq_right j,add_zero,le_refl]

theorem rows_down (p : 0<z) (r : ℕ) : Antitone (fun d => quota z d r) := by
  apply antitone_nat_of_succ_le
  intro d
  rw [quota_sum,quota_sum,two_parts,sum_range_add,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [Nat.add_comm (stride d r)]
  exact bit_le p d r x

theorem trits_down (p : 0<z) (d : ℕ) : Antitone (quota z d) := by
  apply antitone_nat_of_succ_le
  intro r
  rw [quota_sum,quota_sum,three_parts,sum_range_add,sum_range_add,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [Nat.add_comm (stride d r+_),← Nat.add_assoc,Nat.add_comm (stride d r) x]
  exact trit_le p d r x

end

end CollatzAnalysis.Extra
