import CollatzAnalysis.Rhin
import Collatz.CopyGap

namespace CollatzAnalysis.Survival

open Collatz
open scoped Classical
noncomputable section

/-!
# How many periods realize all winners?

Reverse the sign of the two-logarithm comparison from
`CollatzAnalysis.log_gap`. Here the power of three is larger.
Only the close pairs require the external estimate.
-/

open Multiplier FirstRows

theorem reverse_gap (rh : RhinTwo) {d k : ℕ} (a : 2≤k) (b : k≤d)
    (c : 2^d<3^k) : 2^d ≤ d^14*(3^k-2^d) := by
  have hi : (2:ℝ)^d < 3^k := by exact_mod_cast c
  have pos : 0 < (2:ℝ)^d := by positivity
  have lhs := rh d k a b
  have id : Real.log ((3:ℝ)^k / 2^d) =
      (k:ℝ)*Real.log 3 - (d:ℝ)*Real.log 2 := by
    rw [Real.log_div (by positivity) pos.ne',Real.log_pow,Real.log_pow]
  have one := (one_lt_div pos).mpr hi
  rw [abs_sub_comm,← id,abs_of_pos (Real.log_pos one)] at lhs
  have rhs := lhs.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity)) (by positivity))
  rw [div_sub_one pos.ne',← mul_div_assoc,le_div_iff₀ pos,one_mul] at rhs
  have e : ((3^k-2^d:ℕ):ℝ) = (3:ℝ)^k-2^d := by
    rw [Nat.cast_sub c.le]
    push_cast
    rfl
  rw [← e] at rhs
  exact_mod_cast rhs

theorem polynomial_covers (rh : RhinTwo) (n : ℕ) : CoversGaps n (2+n^14) := by
  refine ⟨by omega,?_⟩
  intro d k p u q _ c
  rw [Nat.add_mul]
  have a : 3^k-2^d ≤ n^14*(3^k-2^d) := by
    have v : 0<n := lt_of_lt_of_le p u
    exact Nat.le_mul_of_pos_left _ (by positivity)
  by_cases h : 2≤k ∧ k≤d
  · have t := (reverse_gap rh h.1 h.2 c).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u 14))
    omega
  by_cases b : k≤d
  · have f : k=1 := by omega
    rw [f] at c a ⊢
    norm_num at c a ⊢
    omega
  have t : 3*2^d≤3^k := by
    calc
      3*2^d ≤ 3*3^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3^(d+1) := (Nat.pow_succ' ..).symm
      _ ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem polynomial_copies (rh : RhinTwo) (n : ℕ) :
    CopiesAll n (2+n^14) :=
  covers_all (polynomial_covers rh n)

end

end CollatzAnalysis.Survival
