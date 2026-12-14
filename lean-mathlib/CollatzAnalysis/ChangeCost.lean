import CollatzAnalysis.RivalCount
import CollatzAnalysis.GeometricTail

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# A common bound for a loss and for any change of the ratio

A live word can cease to win, or it can remain live with
a better earlier rival. Both changes have exponentially
small mass at late times in the positive drift regime.
-/

variable {z : ℝ}

theorem rival_rate (P : SavingRate z) {n s : ℕ} (hs : s≤n) :
    mass z (raised s) n ≤ (4+exp P.r)*(n+1:ℝ)^3*P.b^n := by
  have hz : 0<z := lt_of_lt_of_le (by norm_num) P.bias
  have h : n-s+s=n := Nat.sub_add_cancel hs
  rcases le_total (P.J*(n-s)) s with c|c
  · have t := small_factor P.pair_pos P.faster P.back c
    rw [h] at t
    refine (short_save P.bias P.pair_pos P.meetings n s).trans ?_
    rw [mul_assoc]
    have pos := P.pair_pos
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (exp_pos _).le) (by positivity)) t (by positivity) (by positivity)
  have u := (shrink_pos hz P.r).trans_le (le_max_left _ (tilt z P.r))
  have t := big_factor u.le P.slow.le P.positive P.front c
  rw [h] at t
  refine (long_save hz P.tilt_pos.le n s).trans ?_
  apply mul_le_mul _ t (by positivity) (by positivity)
  exact mul_le_mul (le_add_of_nonneg_left (by norm_num))
    (pow_le_pow_right₀ (by simp) (by decide : 2≤3)) (by positivity) (by positivity)

theorem improved_bound (P : SavingRate z) (n : ℕ) :
    mass z Improved n ≤ (4+exp P.r)*(n+1:ℝ)^4*P.b^n := by
  have hz : 0<z := lt_of_lt_of_le (by norm_num) P.bias
  have c : mass z Improved n ≤ ∑ s ∈ range (n+1), mass z (raised s) n := by
    simp_rw [mass_mean hz]
    rw [← Law.sum]
    apply Law.mono
    intro w l
    have a (s : ℕ) : 0≤flag (raised s) w := by unfold flag;split <;> norm_num
    rw [flag]
    split
    · next h =>
        obtain ⟨v,g⟩ := h.attained
        have k := g.2.2.1
        have b := mem_words.mp l
        have j : raised v.length w := ⟨h,v,rfl,g⟩
        have t := single_le_sum (s:=range (n+1)) (f:=fun i => flag (raised i) w)
          (fun i _ => a i) (mem_range.mpr (show v.length<n+1 by omega))
        rwa [flag,ite_eq_left j] at t
    exact sum_nonneg (fun s _ => a s)
  refine c.trans ?_
  calc
    _ ≤ ∑ _s ∈ range (n+1), (4+exp P.r)*(n+1:ℝ)^3*P.b^n :=
      sum_le_sum fun _ g => rival_rate P (Nat.le_of_lt_succ (mem_range.mp g))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring

def Change (w : Word) := Multiplier.Fresh w ∨ Improved w

theorem change_bound (P : SavingRate z) (n : ℕ) :
    mass z Change n ≤ (9+exp P.r)*(n+1:ℝ)^4*P.b^n := by
  have hz : 0<z := lt_of_lt_of_le (by norm_num) P.bias
  have c : mass z Change n ≤ mass z Multiplier.Fresh n + mass z Improved n := by
    simp_rw [mass_mean hz]
    rw [← Law.add]
    apply Law.mono
    intro w _
    by_cases h : Multiplier.Fresh w <;> by_cases g : Improved w <;>
      simp [flag,Change,h,g]
  exact c.trans ((add_le_add (first_loss_bound P n) (improved_bound P n)).trans_eq (by ring))

end

end CollatzAnalysis.Survival
