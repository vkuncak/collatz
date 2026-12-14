import CollatzAnalysis.PeakShare

namespace CollatzAnalysis.Peaks

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.WordGrowth Near

/-!
# Let the factor, radius and fall count increase together

For t at least 16^j steps, allow j falls. Ask for isolation by
a factor of 3^j throughout a window with 2^(2^j) starts on each
side. Even with uniqueness in the entire band the exceptional
fraction among the high starts is bounded by 15j/2^j.
-/

theorem reserve_power (j : ℕ) :
    reserve j (2^j) j+j ≤ 15*8^j := by
  have a : j≤2^j := (Nat.lt_two_pow_self (n:=j)).le
  have c := Nat.two_pow_pos j
  have h : 2^(j+j+1)-1 ≤ 2*4^j := by
    rw [Nat.pow_succ',Nat.pow_add,← Nat.mul_pow]
    exact Nat.sub_le ..
  have g : 2^j+1+(2*(j+j)+1) ≤ 7*2^j := by omega
  have e := Nat.mul_le_mul h g
  have r : 2*4^j*(7*2^j) = 14*8^j := by
    rw [Nat.mul_assoc,Nat.mul_left_comm (4^j),← Nat.mul_pow,← Nat.mul_assoc]
  rw [r] at e
  have q := le_trans a (Nat.pow_le_pow_left (by decide : 2≤8) j)
  unfold reserve span
  rw [← Nat.mul_add]
  omega

theorem growing_error {t j : ℕ} (ht : 16^j≤t) :
    lossBound t j (2^j) j ≤ 15*(j:ℝ)/2^j := by
  have h : (reserve j (2^j) j+j)*j*2^j ≤ 15*j*(t+j) := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (reserve_power j)))
    have w : 15*8^j*j*2^j=15*j*16^j := by
      rw [Nat.mul_right_comm 15, Nat.mul_assoc,← Nat.mul_pow]
    rw [w]
    exact Nat.mul_le_mul_left _ (by omega)
  have a : 0<t := lt_of_lt_of_le (by positivity) ht
  rw [lossBound,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem growing_share {t j : ℕ} (p : 0<j) (ht : 16^j≤t) :
    1-15*(j:ℝ)/2^j ≤ share t j (2^j) j ∧ share t j (2^j) j ≤ 1 := by
  have m := Nat.lt_two_pow_self (n:=j)
  have b := lt_of_lt_of_le m (le_trans (Nat.pow_le_pow_left (by decide : 2≤16) j) ht)
  obtain ⟨lo,hi⟩ := share_bounds p m.le b j
  exact ⟨le_trans (sub_le_sub_left (growing_error ht) _) lo,hi⟩

theorem growing_limit (t : ℕ → ℕ) (h : ∀ᶠ j in atTop, 16^j≤t j) :
    Tendsto (fun j => share (t j) j (2^j) j) atTop (𝓝 1) := by
  have p : Tendsto (fun j : ℕ => 1-15*(j:ℝ)/2^j) atTop (𝓝 1) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
    simpa only [pow_one,mul_div_assoc,mul_zero,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (a.const_mul 15)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' p tendsto_const_nhds
  · filter_upwards [h,eventually_gt_atTop 0] with j ht hj
    exact (growing_share hj ht).1
  filter_upwards [h,eventually_gt_atTop 0] with j ht hj
  exact (growing_share hj ht).2

end

end CollatzAnalysis.Peaks
