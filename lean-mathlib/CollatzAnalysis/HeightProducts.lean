import CollatzAnalysis.FrozenRows

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# The actual products of neighboring heights

Rows matched by time k contribute their own square. The
other products through time n are bounded by the remaining
product of the slope weights, with a factor allowing the second
row to start outside the first binary period. Take n large
for fixed k and then increase k.
-/

def saved (d k n x : ℕ) := if Met d k x then pairMass d n x else 0

theorem saved_eq {k n : ℕ} (h : k≤n) (d x : ℕ) :
    saved d k n x = if Met d k x then weight n x else 0 := by
  rw [saved]
  split
  · rename_i q
    exact met_mass (q.later h)
  exact rfl

theorem saved_total {k n : ℕ} (h : k≤n) (d : ℕ) :
    ∑ x ∈ range (2^n), saved d k n x = lower d k := by
  induction n,h using Nat.le_induction with
  | base => simp only [saved_eq le_rfl,lower,bank]
  | succ n h ih =>
    rw [two_children,← ih]
    apply sum_congr rfl
    intro x _
    have e : Met d k (x+2^n) ↔ Met d k x := by
      rw [met_mod,met_mod d k x,Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h)]
      simp
    simp only [saved_eq (Nat.le_succ_of_le h),saved_eq h,e]
    split
    · exact weight_step ..
    simp

theorem height_first {n x : ℕ} (h : x<2^n) : Collatz.walk n x < scale n x := by
  obtain ⟨w,p,rfl⟩ := row_exists h
  have ⟨a,b⟩ := row_data (mem_words.mp p)
  rw [scale,a,b]
  exact residue_lt _

theorem height_later {n x : ℕ} (h : x<2^n) (d : ℕ) :
    Collatz.walk n (x+d) ≤ scale n (x+d)*(d+1) := by
  have l := walk_lift n ((x+d)%2^n) ((x+d)/2^n)
  rw [Nat.mod_add_div] at l
  have v := height_first (Nat.mod_lt (x+d) (by positivity : 0<2^n))
  have m : (x+d)/2^n ≤ d := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have a : 0 < 2^n := by positivity
    nlinarith
  rw [scale,l.2,l.1,mul_add,mul_one,add_comm _ (3^_)]
  exact add_le_add v.le (Nat.mul_le_mul_left _ m)

def productHeight (d n x : ℕ) :=
  (Collatz.walk n x:ℝ)*Collatz.walk n (x+d)/10^n

def cross (d n : ℕ) := ∑ x ∈ range (2^n), productHeight d n x

theorem height_domination {n x : ℕ} (h : x<2^n) (d : ℕ) :
    productHeight d n x ≤ (d+1:ℝ)*pairMass d n x := by
  rw [productHeight,pairMass,product,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.mul_le_mul (height_first h).le (height_later h d)).trans_eq
    (show scale n x * (scale n (x+d)*(d+1)) = (d+1)*(scale n x * scale n (x+d)) by ring)

theorem product_frozen {k n : ℕ} (h : k≤n) (d : ℕ) :
    frozen d k n ≤ cross d n ∧
      cross d n ≤ frozen d k n + (d+1:ℝ)*(upper d n-lower d k) := by
  have exactRow (x : ℕ) (p : Met d k x) : productHeight d n x = columnSquare n x := by
    rw [productHeight,columnSquare,← (p.later h).1,sq]
  constructor
  · apply sum_le_sum
    intro x _
    split
    · rename_i p
      exact (exactRow x p).ge
    unfold productHeight
    positivity
  rw [← saved_total h,frozen,cross,upper,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [saved]
  split
  · rename_i p
    simp [exactRow x p]
  simpa only [zero_add,sub_zero] using height_domination (mem_range.mp hx) d

theorem cross_limit (d : ℕ) :
    Tendsto (cross d) atTop (𝓝 (rho d*(1/3:ℝ))) := by
  have q := (lower_limit d).mul_const (1/3:ℝ)
  apply tendsto_order.mpr
  constructor
  · intro a h
    obtain ⟨k,hk⟩ := (q.eventually (lt_mem_nhds h)).exists
    filter_upwards [eventually_ge_atTop k,(frozen_limit d k).eventually
      (lt_mem_nhds hk)] with n hn e
    exact lt_of_lt_of_le e (product_frozen hn d).1
  intro b h
  have p := q.add (((lower_limit d).const_sub (rho d)).const_mul (d+1:ℝ))
  rw [sub_self,mul_zero,add_zero] at p
  obtain ⟨k,hk⟩ := (p.eventually (gt_mem_nhds h)).exists
  have g := (frozen_limit d k).add (((upper_limit d).sub_const (lower d k)).const_mul (d+1:ℝ))
  filter_upwards [eventually_ge_atTop k,g.eventually (gt_mem_nhds hk)] with n hn e
  exact lt_of_le_of_lt (product_frozen hn d).2 e

theorem rho_zero : rho 0 = 1 := by
  have h := bracket 0 0
  norm_num [lower,smaller,bank,Met,weight,Neighbors.square,oddCount] at h
  exact le_antisymm h.2 h.1

theorem one_column : Tendsto (cross 0) atTop (𝓝 (1/3:ℝ)) := by
  simpa only [rho_zero,one_mul] using cross_limit 0

def unscaled (d n : ℕ) := ∑ x ∈ range (2^n), Collatz.walk n x * Collatz.walk n (x+d)

theorem cross_exact (d n : ℕ) : cross d n = (unscaled d n:ℝ)/10^n := by
  simp only [cross,productHeight,unscaled,← sum_div,Nat.cast_sum,Nat.cast_mul]

theorem neighbors (d : ℕ) :
    Tendsto (fun n => (unscaled d n:ℝ)/unscaled 0 n) atTop (𝓝 (rho d)) := by
  have a := (cross_limit d).div one_column (by norm_num)
  rw [mul_div_cancel_right₀ _ (by norm_num : (1/3:ℝ) ≠ 0)] at a
  apply a.congr
  intro n
  rw [Pi.div_apply,cross_exact,cross_exact,div_div_div_cancel_right₀ (by positivity)]

end

end CollatzAnalysis.Pairs
