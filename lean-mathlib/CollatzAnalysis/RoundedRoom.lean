import CollatzAnalysis.RowMoments

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# A strict bound for the expected number of available gaps

Count whole units of the correction. If the word begins
with several rises, use the square of the remaining allowance.
Otherwise use the allowance itself. Both majorize its integer
part. The parameter a remembers the scaling from the rises
already read.
-/

def cap : ℕ → ℝ → Word → ℝ
  | 0,a,w => (a*room w)^2
  | _+1,_,[] => 0
  | _+1,a,false::w => a*room (false::w)
  | m+1,a,true::w => cap m (a*(2/3)) w

def price : ℕ → ℝ → ℝ
  | 0,a => a^2 * (3/2)
  | m+1,a => a/5 + (9/10) * price m (a*(2/3))

theorem floor_square {x : ℝ} (p : 0≤x) : (⌊x⌋₊:ℝ) ≤ x^2 := by
  by_cases h : 1≤x
  · exact (Nat.floor_le p).trans (by nlinarith)
  rw [Nat.floor_eq_zero.mpr (lt_of_not_ge h),Nat.cast_zero]
  exact sq_nonneg _

theorem floor_cap (m : ℕ) {a : ℝ} (p : 0≤a) (w : Word) :
    (⌊a*room w⌋₊:ℝ) ≤ cap m a w := by
  induction m generalizing a w with
  | zero => exact floor_square (mul_nonneg p (room_nonneg w))
  | succ m ih =>
    match w with
    | [] => simp [cap,room_empty]
    | false::w => exact Nat.floor_le (mul_nonneg p (room_nonneg _))
    | true::w =>
      rw [cap,room_rise,← mul_assoc]
      exact ih (by positivity) w

theorem price_nonneg (m : ℕ) {a : ℝ} (p : 0≤a) : 0≤price m a := by
  induction m generalizing a with
  | zero => rw [price]; positivity
  | succ m ih => rw [price]; exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (ih (by positivity)))

theorem cap_mean (m n : ℕ) {a : ℝ} (p : 0≤a) :
    (draw nine n).mean (cap m a) ≤ price m a := by
  induction m generalizing a n with
  | zero =>
    simp only [cap,mul_pow]
    rw [Law.lmul,price]
    exact mul_le_mul_of_nonneg_left (second_bound n) (sq_nonneg _)
  | succ m ih =>
    cases n with
    | zero => rw [draw_zero,cap]; exact price_nonneg _ p
    | succ n =>
      rw [draw_step,price]
      simp only [cap,room_fall]
      rw [Law.lmul,Law.add,Law.lmul,Law.const]
      have f := mul_le_mul_of_nonneg_left (first_bound n) p
      unfold first at f
      linarith [ih n (show 0≤a*(2/3) by positivity)]

theorem whole_mean (n : ℕ) :
    (draw nine n).mean (fun w => (⌊room w⌋₊:ℝ)) ≤ 296/625 := by
  have h := cap_mean 4 n (show (0:ℝ)≤1 by norm_num)
  norm_num [price] at h
  apply le_trans _ h
  apply Law.mono
  intro w _
  simpa only [one_mul] using floor_cap 4 (show (0:ℝ)≤1 by norm_num) w

end

end CollatzAnalysis.Pairs
