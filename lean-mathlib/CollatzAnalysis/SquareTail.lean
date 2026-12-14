import CollatzAnalysis.GeometricTail
import CollatzAnalysis.LiveHeights

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# A concrete error certificate for the limiting fraction

At odds nine to one the price calculation gave a feasible
$\rho=1-20^{-20}$ for pairs. Choose a block size large
enough to pay for all addresses. The error is a very loose
upper bound. It tends to zero without any hypothesis about
Collatz orbits on positive integers.
-/

def span : ℕ := 8*20^20
def stepBase (J : ℕ) : ℝ := 1-1/(5*((J:ℝ)+1))
def tailBase (J : ℕ) : ℝ := 1-1/(25*((J:ℝ)+1))

theorem base_bounds (J : ℕ) :
    0<tailBase J ∧ tailBase J<1 ∧ stepBase J≤tailBase J^5 ∧
    stepBase J<1 ∧ 4/5≤stepBase J^(J+1) := by
  have a := one_add_mul_sub_le_pow (show -1≤tailBase J by
    rw [tailBase]
    have h : 1/(25*((J:ℝ)+1))<1 := by
      rw [div_lt_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) J]
    linarith) 5
  have g : 1/(5*((J:ℝ)+1))<1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) J]
  have s := one_add_mul_sub_le_pow (show -1≤stepBase J by unfold stepBase;linarith) (J+1)
  unfold tailBase stepBase at *
  push_cast at a s
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) J]
  · exact sub_lt_self _ (by positivity)
  · exact (show 1-1/(5*((J:ℝ)+1))=
      1+5*(1-1/(25*((J:ℝ)+1))-1) by field_simp;ring).trans_le a
  · exact sub_lt_self _ (by positivity)
  exact (show 4/5=1+((J:ℝ)+1)*(1-1/(5*((J:ℝ)+1))-1) by field_simp;ring).trans_le s

theorem pay_addresses {ρ : ℝ} (p : 0<ρ) (q : ρ≤1)
    (J : ℕ) (h : 8≤(J:ℝ)*(1-ρ)) : 6*ρ^J≤4/5 := by
  have a := one_add_mul_le_pow (show -2≤1-ρ by linarith) J
  have l : (1+(1-ρ))*ρ≤1 := by nlinarith [sq_nonneg (1-ρ)]
  have u : 9*ρ^J≤1 := calc
    _ ≤ (1+(1-ρ))^J*ρ^J :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) p.le) l
  linarith

theorem pair_span : 8≤(span:ℝ)*(1-speed squarePrice) := by
  rw [square_speed,span]
  norm_num

theorem span_large {ρ : ℝ} (h : 8≤(span:ℝ)*(1-ρ)) : ρ≤stepBase span := by
  rw [stepBase,le_sub_comm,div_le_iff₀ (by positivity)]
  have p : 0<(span:ℝ) := by unfold span;positivity
  have t : 0≤1-ρ := by nlinarith
  nlinarith

def squareRate : SavingRate 9 where
  r := log 2
  ρ := speed squarePrice
  b := stepBase span
  J := span
  bias := by norm_num
  tilt_pos := log_pos (by norm_num)
  pair_pos := (speed_range squarePrice).1
  faster := span_large pair_span
  slow := (base_bounds span).2.2.2.1
  front := by
    apply le_trans _ (base_bounds span).2.2.2.2
    rw [shrink,tilt,factor_two,exp_log (by norm_num)]
    norm_num
  back := (pay_addresses (speed_range squarePrice).1
    (speed_range squarePrice).2.1.le span pair_span).trans (base_bounds span).2.2.2.2
  meetings := by
    intro s a
    rw [square_speed]
    exact square_meeting s a

def squareError (n : ℕ) := 5/(1-tailBase span)^5 * tailBase span^(n+1)

theorem square_interval (n : ℕ) :
    wins 9 n-squareError n ≤ share 9 Live ∧ share 9 Live ≤ wins 9 n := by
  obtain ⟨p,q,c,_⟩ := base_bounds span
  obtain ⟨h,t⟩ := survival_error squareRate p q c n
  exact ⟨sub_le_comm.mp t,sub_nonneg.mp h⟩

theorem square_error_zero : Tendsto squareError atTop (𝓝 0) := by
  obtain ⟨p,q,_⟩ := base_bounds span
  have a := ((tendsto_pow_atTop_nhds_zero_of_lt_one p.le q).mul_const (tailBase span)).const_mul
    (5/(1-tailBase span)^5)
  unfold squareError
  simpa only [← pow_succ,zero_mul,mul_zero] using a

theorem squared_share_interval (n : ℕ) :
    ∃ c : ℝ, wins 9 n-squareError n ≤ c ∧ c ≤ wins 9 n ∧
      Tendsto (fun m => (winningSquares m:ℝ)/allSquares m) atTop (𝓝 c) :=
  ⟨_,(square_interval n).1,(square_interval n).2,squared_share⟩

end

end CollatzAnalysis.Survival
