import CollatzAnalysis.TurnMean
import Collatz.QuarterStep

/-!
# One unit at every step

After changing coordinates to $4x+1$, each step adds one and
then multiplies. At a given cap on all suffix multipliers,
divide by the cap. The weights are the ratio of the successive
suffix multipliers to this cap.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows

noncomputable def prefixPay (w : Word) (i : ℕ) : ℝ :=
  2^i / 3^ones (w.take i)

noncomputable def allPay (w : Word) : ℝ :=
  ∑ i ∈ range w.length, prefixPay w i

theorem prefix_pos (w : Word) (i : ℕ) : 0<prefixPay w i := by
  unfold prefixPay
  positivity

theorem pay_cons (i : ℕ) (b : Bool) (w : Word) :
    prefixPay (b::w) (i+1)*3^b.toNat = 2*prefixPay w i := by
  have g : ones (b::w.take i)=ones (w.take i)+b.toNat := by
    cases b <;> simp [before_fall,before_rise]
  rw [prefixPay,prefixPay,List.take_succ_cons,g,pow_add,pow_succ]
  field_simp
  rw [pow_add,mul_comm]

theorem paid_total (w : Word) : allPay w*3^ones w=wholeCost w := by
  induction w with
  | nil => simp [allPay,wholeCost]
  | cons b w ih =>
    have g : ones (b::w)=ones w+b.toNat := by cases b <;> simp [before_fall,before_rise]
    have e : prefixPay (b::w) 0 = 1 := by simp [prefixPay,ones]
    rw [wholeCost,allPay,List.length_cons,sum_range_succ',e,g,pow_add]
    push_cast
    rw [pow_add]
    have t : (∑ i ∈ range w.length,prefixPay (b::w) (i+1))*3^b.toNat = 2*allPay w := by
      rw [sum_mul,allPay,mul_sum]
      exact sum_congr rfl (fun i _ => pay_cons _ _ _)
    rw [add_mul,one_mul,mul_left_comm,t,← ih]
    ring

noncomputable def addCost (w : Word) : ℝ := (C w:ℝ)/3^ones w

theorem all_pay_cost (w : Word) :
    4*addCost w+(2:ℝ)^w.length/3^ones w=1+allPay w := by
  have e : 4*(C w:ℝ)+2^w.length=3^ones w+(wholeCost w:ℝ) := by exact_mod_cast whole_eq w
  unfold addCost
  apply mul_right_cancel₀ (show (3:ℝ)^ones w≠0 by positivity)
  rw [add_mul,add_mul (1:ℝ),one_mul,paid_total]
  field_simp
  linarith

theorem tag_cost (w : Word) :
    (tag w:ℝ) ≤ addCost w ∧ addCost w < tag w+1 := by
  have a : tag w * 3^ones w ≤ C w := Nat.div_mul_le_self _ _
  have b : C w < (tag w+1)*3^ones w :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (Nat.lt_succ_self _)
  unfold addCost
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

noncomputable def payRatio (n y : ℕ) (w : Word) : ℝ :=
  ((2:ℝ)^n*3^ones w)/(profile n y*2^w.length)

theorem pos_profile (n y : ℕ) : (0:ℝ)<profile n y := by
  exact_mod_cast (Nat.lt_of_lt_of_le (Nat.two_pow_pos n) (profile_bounds n y).1)

theorem payRatio_pos (n y : ℕ) (w : Word) : 0<payRatio n y w := by
  have := pos_profile n y
  unfold payRatio
  positivity

theorem pay_cap {x y n i : ℕ} {w : Word}
    (a : Line w x y) (l : w.length≤n) (h : i≤w.length) :
    payRatio n y w * prefixPay w i ≤ 1 := by
  have t := Multiplier.scale_bound a l i
  rw [List.length_take,Nat.min_eq_left h] at t
  have p := pos_profile n y
  rw [payRatio,prefixPay,div_mul_div_comm,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast t

theorem ratio_le {x y n : ℕ} {w : Word}
    (a : Line w x y) (l : w.length≤n) : payRatio n y w ≤ 1 := by
  simpa [prefixPay,ones] using pay_cap (i:=0) a l (Nat.zero_le _)

theorem ratio_endpoint {x y : ℕ} (n : ℕ) {w : Word} (a : Line w x y) :
    (2:ℝ)^n * y / profile n y=payRatio n y w*(x+addCost w) := by
  have e : (2:ℝ)^w.length * y=3^ones w * x+(C w:ℝ) := by
    exact_mod_cast (show 2^w.length*y=3^ones w*x+C w from a)
  have := pos_profile n y
  unfold payRatio addCost
  field_simp
  linear_combination e

theorem error_le_unrounded (n y : ℕ) :
    (excess n y:ℝ)+leastInput n y ≤ (2:ℝ)^n*y/profile n y := by
  rw [le_div_iff₀ (pos_profile n y)]
  have e : excess n y+leastInput n y=profileStart n y :=
    Nat.sub_add_cancel (input_bounds n y).1
  have h : (excess n y+leastInput n y)*profile n y≤2^n*y := by
    rw [e]
    exact Nat.div_mul_le_self _ _
  exact_mod_cast h

theorem paid_error {n y : ℕ} {w : Word} (a : Line w (leastInput n y) y)
    (l : w.length ≤ n) :
    4*(excess n y:ℝ)+4*(1-payRatio n y w)*leastInput n y ≤ 1+payRatio n y w*allPay w := by
  have d := error_le_unrounded n y
  rw [ratio_endpoint n a] at d
  have q := payRatio_pos n y w
  have g := mul_le_mul_of_nonneg_left
    (show 4*addCost w≤1+allPay w by linarith [all_pay_cost w,
      show (0:ℝ) ≤ 2^w.length/3^ones w by positivity]) q.le
  linarith only [g,d,ratio_le a l]

end CollatzAnalysis.Survival
