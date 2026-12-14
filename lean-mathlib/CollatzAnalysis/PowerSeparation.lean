import CollatzAnalysis.Farey
import Collatz.PowerGap

/-!
# An unconditional gap between powers of two and three

We need `3^K < 2^K (2^P - 3^K)` whenever `K ≥ 2` and `3^K < 2^P`.
This is weaker than a polynomial lower bound for a linear form in
logarithms. The first two rational comparisons from the cycle proof
suffice for the whole middle range. At very large exponents use
Lee Marshall’s effective Gelfond estimate directly.

The small kernel check and the reduction to `P ≤ 2K` are shared with
the earlier argument via Rhin's estimate.
-/

namespace CollatzAnalysis

open Collatz.PowerGap Gelfond

/-- For large exponents the Gelfond estimate exceeds the reciprocal
of the power of two needed in this argument. -/
theorem far_gap {P K : ℕ} (pos : 0 < Lam P K) (huge : 10^100 ≤ K) :
    1 / (2:ℝ)^K < Lam P K := by
  have h := effMeasure100 P K huge
  change Real.exp _ < |Lam P K| at h
  rw [abs_of_pos pos] at h
  apply lt_of_le_of_lt _ h
  rw [one_div,← Real.exp_log (by positivity : (0:ℝ) < 2^K),
    Real.log_pow,← Real.exp_neg,Real.exp_le_exp]
  have low : 1 / (2:ℝ)^80 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) K)]

set_option maxRecDepth 4000 in
/-- Only two Farey certificates are needed between the small and
very large ranges. -/
theorem reciprocal_gap {P K : ℕ} (high : 128 ≤ K) (le : P ≤ 2*K)
    (pos : 0 < Lam P K) : 1 / (2:ℝ)^K < Lam P K := by
  by_cases huge : 10^100 ≤ K
  · exact far_gap pos huge
  by_cases split : 341 ≤ K
  · have cost : P < 2*10^100 := by omega
    have q := Farey.middle (P:=P) (O:=K) pos cost
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) split)) q
  have cost : P < 2^77 := by omega
  have q := Farey.large (P:=P) (O:=K) pos cost
  exact lt_of_le_of_lt ((one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) high)).trans
    (by norm_num : 1/(2:ℝ)^128 ≤ 9/(10000*2^71))) q

/-- The exact natural-number inequality needed for both the inverse
comparison and consecutive landings. -/
theorem power_gap : Separation := by
  intro P K two pk
  by_cases low : K < 128
  · exact small two low pk
  have high : 128 ≤ K := by omega
  by_contra! fail
  have bounds := limits high pk fail
  have hi : (3:ℝ)^K < 2^P := by exact_mod_cast pk
  have pos : 0 < (3:ℝ)^K := by positivity
  have id : Real.log ((2:ℝ)^P / 3^K) = Lam P K := by
    rw [Real.log_div (by positivity) pos.ne', Real.log_pow, Real.log_pow]
    rfl
  have l := Real.log_pos ((one_lt_div pos).mpr hi)
  rw [id] at l
  have g := reciprocal_gap high bounds.2 l
  rw [← id] at g
  have rhs := g.trans_le (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one pos.ne', div_lt_div_iff₀ (by positivity) pos, one_mul, mul_comm _ ((2:ℝ)^K)] at rhs
  have e : ((2^P-3^K:ℕ):ℝ) = (2:ℝ)^P-3^K := by
    rw [Nat.cast_sub pk.le]
    push_cast
    rfl
  rw [← e] at rhs
  apply Nat.not_le_of_gt _ fail
  exact_mod_cast rhs

end CollatzAnalysis
