import CollatzAnalysis.ScoreLog

/-!
# Excluding multiples of three from a binary class

Among the high parts $j=16,\ldots,31$ in $x=j2^m+r$,
one residue class modulo three makes $x$ a multiple of
three. Omitting any one of the three classes reduces the
sum of the possible reciprocal weights below one half.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

theorem exclude {q r : ℕ} (unit : q%3 ≠ 0) :
    ∃ a < 3, ∀ j : ℕ, (j*q+r)%3 ≠ 0 → j%3 ≠ a := by
  let a := ((3-r%3)*(q%3))%3
  refine ⟨a,by unfold a;omega,fun j h p => ?_⟩
  rw [Nat.add_mod,Nat.mul_mod,p] at h
  unfold a at h
  rcases (show q%3=1 ∨ q%3=2 by omega) with e|e <;> rw [e] at h <;> omega

theorem unit_pow (m : ℕ) : 2^m%3 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ,Nat.mul_mod];omega

theorem third (a : ℕ) (lo : a < 3) :
    ∑ j ∈ Ico 16 32, (if j%3≠a then weight j else 0) ≤ 1/2 := by
  rw [sum_Ico_eq_sum_range]
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>
    norm_num [weight,sum_range_succ]

def unitKeys (m : ℕ) :=
  (keys m).filter fun a => (a.1*2^m + a.2)%3 ≠ 0

theorem per_low (r m : ℕ) :
    ∑ j ∈ Ico 16 32, (if (j*2^m+r)%3 ≠ 0 then weight j/2^m else 0)
      ≤ (1/2:ℝ)/2^m := by
  obtain ⟨a,l,h⟩ := exclude (r:=r) (unit_pow m)
  calc
    _ ≤ ∑ j ∈ Ico 16 32, (if j%3 ≠ a then weight j else 0) / 2^m := by
      apply sum_le_sum
      intro j _
      by_cases z : (j*2^m+r)%3 ≠ 0
      · rw [ite_eq_left z, ite_eq_left (h j z)]
      rw [ite_eq_right z]
      split
      · exact div_nonneg (nonneg j) (by positivity)
      simp
    _ ≤ _ := by
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_le_mul_of_nonneg_right (third a l) (by positivity)

theorem unit_capacity (m : ℕ) :
    ∑ a ∈ unitKeys m, price m a ≤ 1/2 * share m := by
  rw [unitKeys,sum_filter,keys,sum_product,sum_comm]
  apply le_trans (b:=∑ _r ∈ pool m,(1/2:ℝ)/2^m)
  · exact sum_le_sum fun r _ => per_low r m
  rw [sum_const,nsmul_eq_mul,share]
  exact le_of_eq (by ring)

end CollatzAnalysis.ScoreBound
