import CollatzAnalysis.OddMass
import CollatzAnalysis.PolynomialCopies
import Collatz.VisitorGap

/-!
# A cutoff depending on the number of falls

Use `Gelfond.effMeasure100` and the one-sided approximation to
$\log_2 3$ already available in `GapBelow`. This gives an
unconditional bound with base much less than two. Only a
base below $6/5$ is needed to sum over all odd depths.

An independent polynomial bound follows under the explicit
two-logarithm assumption `RhinTwo`.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

open Gelfond WordGrowth

theorem polynomial_visitors (rh : RhinTwo) {x n : ℕ} (p : ¬Loss x n) (a : 0<x)
    (b : (2+(3*falls n x+1)^14)*falls n x≤x) : OddPrefixes x n :=
  strict_visitors p a rfl (polynomial_covers rh _) (by omega) b

set_option maxRecDepth 4500
set_option exponentiation.threshold 350

theorem lower_short {d k j : ℕ} (l : 342≤j) (low : k<10^100) (neg : Lam d k<0) :
    1/(2:ℝ)^j < -Lam d k := by
  have h := negative_middle low neg
  apply lt_of_le_of_lt _ h
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) l)

theorem small_negative {d k e : ℕ} (l : k≤3*e+1) (neg : Lam d k<0) :
    1/(2:ℝ)^(342+e/8) < -Lam d k := by
  by_cases low : k<10^100
  · exact lower_short (by omega) low neg
  have h := effMeasure100 d k (by omega)
  change Real.exp _ < |Lam d k| at h
  rw [abs_of_neg neg] at h
  apply lt_of_le_of_lt _ h
  rw [one_div,← Real.exp_log (by positivity : (0:ℝ)<2^(342+e/8)),Real.log_pow,
    ← Real.exp_neg,Real.exp_le_exp]
  have a : (k:ℝ)≤24*((342+e/8:ℕ):ℝ) := by exact_mod_cast (by omega : k≤24*(342+e/8))
  have b : 1/(2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (342+e/8)),
    Nat.cast_nonneg (α:=ℝ) k]

theorem fall_gap_cover (e : ℕ) : CoversGaps (3*e+1) (2^(343+e/8)) := by
  refine ⟨by positivity,?_⟩
  intro d k _ _ _ l gt
  have hi : (2:ℝ)^d < 3^k := by exact_mod_cast gt
  have pos : 0 < (2:ℝ)^d := by positivity
  have id : Real.log ((3:ℝ)^k / 2^d) = -Lam d k := by
    rw [Real.log_div (by positivity) pos.ne', Real.log_pow, Real.log_pow,Lam]
    ring
  have h := Real.log_pos ((one_lt_div pos).mpr hi)
  rw [id] at h
  have g := small_negative l (by linarith : Lam d k<0)
  rw [← id] at g
  have rhs := g.trans_le (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one pos.ne',div_lt_div_iff₀ (by positivity) pos,one_mul,mul_comm _ ((2:ℝ)^(342+e/8))] at rhs
  have u : ((3^k-2^d:ℕ):ℝ) = (3:ℝ)^k-2^d := by
    rw [Nat.cast_sub gt.le]
    push_cast
    rfl
  rw [← u] at rhs
  have r : 2^d < 2^(342+e/8)*(3^k-2^d) := by exact_mod_cast rhs
  have f := Nat.le_mul_of_pos_left (3^k-2^d) (Nat.two_pow_pos (342+e/8))
  rw [show 343+e/8=342+e/8+1 by omega,pow_succ',mul_assoc]
  omega

theorem slow_visitors {x n : ℕ} (p : ¬Loss x n) (a : 0<x)
    (b : 2^(343+falls n x/8)*falls n x≤x) : OddPrefixes x n :=
  strict_visitors p a rfl (fall_gap_cover _) (by
    exact Nat.le_trans (by decide : 2≤2^1)
      (Nat.pow_le_pow_right (by decide) (by omega))) b

theorem exception_card (h e : ℕ) :
    (exceptions h e).card ≤ 2^(343+e/8)*e := by
  have u : exceptions h e ⊆ range (2^(343+e/8)*e) := fun _ t =>
    mem_range.mpr ((mem_exceptions.mp t).cutoff (fall_gap_cover e) (by
      exact Nat.le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by decide) (by omega))))
  simpa only [card_range] using card_le_card u

theorem eighth_power (e : ℕ) : (2:ℝ)^(e/8) ≤ (9/8:ℝ)^e := by
  calc
    _ ≤ ((9/8:ℝ)^8)^(e/8) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem weighted_visitors (h e : ℕ) :
    2^h * exceptionalWeight h e ≤ 2^343 * (e:ℝ) * (9/16:ℝ)^e := by
  have z : ((exceptions h e).card:ℝ) ≤ (2:ℝ)^(343+e/8)*e := by exact_mod_cast exception_card h e
  rw [exceptionalWeight,pow_add,← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (2:ℝ)^h≠0)]
  rw [div_le_iff₀ (by positivity),mul_assoc, mul_assoc, ← mul_pow]
  rw [pow_add,mul_comm _ (e:ℝ), mul_left_comm] at z
  rw [show 9/16*2=(9/8:ℝ) by norm_num]
  exact z.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (eighth_power _) (by positivity)) (by positivity))

end CollatzAnalysis.Survival
