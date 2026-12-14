import CollatzAnalysis.WordPacking

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Real

/-!
# A small correction guarantees a ballot word

The score $D$ is the logarithm of the multiplier in bits.
For each fall add $\exp(-rD)$ at the prefix **before** the
fall. Call the sum $R_r$. At $r=\log 2$ this is exactly
$(C(w)+2^{|w|})/3^{h(w)}-1$. We also use smaller positive
$r$ to reach all biases with positive mean score.

If $R_r\le1/2$, every fall has at least one bit in hand.
Thus all prefix scores are nonnegative. These are precisely
the paths on which the counting argument can start.
-/

def factor (r : ℝ) (w : Word) := exp (-r * score w)

def risk (r : ℝ) : Word → ℝ
  | [] => 0
  | false::w => 1 + exp r * risk r w
  | true::w => exp (-r*(kappa-1)) * risk r w

theorem score_append (u v : Word) : score (u++v) = score u + score v := by
  rw [score,score,score,List.length_append,ones_append]
  push_cast
  ring

@[simp] theorem score_empty : score [] = 0 := by simp [score,ones]

@[simp] theorem score_fall : score [false] = -1 := by simp [score,ones]

@[simp] theorem score_rise : score [true] = kappa-1 := by simp [score,ones]

theorem factor_append (r : ℝ) (u v : Word) :
    factor r (u++v) = factor r u * factor r v := by
  rw [factor,factor,factor,score_append,mul_add,exp_add]

theorem factor_pos (r : ℝ) (w : Word) : 0<factor r w := exp_pos _

@[simp] theorem factor_empty (r : ℝ) : factor r [] = 1 := by simp [factor]

@[simp] theorem factor_fall (r : ℝ) : factor r [false] = exp r := by simp [factor]

@[simp] theorem factor_rise (r : ℝ) : factor r [true] = exp (-r*(kappa-1)) := by simp [factor]

theorem risk_nonneg (r : ℝ) (w : Word) : 0 ≤ risk r w := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih => cases b <;> rw [risk] <;> positivity

theorem risk_append (r : ℝ) (u v : Word) :
    risk r (u++v) = risk r u + factor r u * risk r v := by
  induction u with
  | nil => simp [risk]
  | cons b w ih =>
    have e : factor r (b::w) = factor r [b]*factor r w := factor_append r [b] w
    cases b <;> simp only [List.cons_append,risk,ih,e,factor_fall,factor_rise] <;> ring

theorem factor_two : exp (-(log 2)*(kappa-1))=2/3 := by
  have e : log 2*kappa=log 3 := by
    simp only [kappa,lg,logb,Nat.cast_ofNat]
    field_simp
  rw [show -(log 2)*(kappa-1)=log 2-log 3 by linarith,exp_sub,
      exp_log (by norm_num),exp_log (by norm_num)]

theorem risk_exact (w : Word) :
    (risk (log 2) w + 1)*3^ones w = C w + (2:ℝ)^w.length := by
  induction w with
  | nil => simp [risk,C,ones]
  | cons b w ih =>
    cases b
    · rw [risk,exp_log (by norm_num),ones_fall,List.length_cons,pow_succ,C]
      simp only [Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_zero]
      linarith
    rw [risk,factor_two,ones_rise,List.length_cons,pow_succ,pow_succ,C]
    simp only [↓reduceIte,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
    linarith

theorem score_iff (w : Word) : 0≤score w ↔ 2^w.length≤3^ones w := by
  have a : lg (2^w.length) ≤ lg (3^ones w) ↔ 2^w.length≤3^ones w := by
    unfold lg
    rw [logb_le_logb (by norm_num) (by positivity) (by positivity),Nat.cast_le]
  rwa [lg_pow,lg_pow,lg_two,mul_one,← sub_nonneg] at a

theorem risk_prefix (r : ℝ) (u v : Word) : risk r u ≤ risk r (u++v) := by
  rw [risk_append]
  exact le_add_of_nonneg_right (mul_nonneg (factor_pos ..).le (risk_nonneg ..))

theorem small_end {r : ℝ} (b : 0<r) (c : r≤log 2) {w : Word}
    (h : risk r w≤1/2) : 0≤score w ∧ risk (log 2) w≤risk r w := by
  revert h
  rw [← List.reverse_reverse w]
  generalize w.reverse=u
  induction u with
  | nil => simp [risk]
  | cons i u ih =>
    rw [List.reverse_cons]
    intro e
    obtain ⟨a,d⟩ := ih ((risk_prefix r ..).trans e)
    rw [score_append,risk_append,risk_append]
    cases i
    · have l : factor r u.reverse ≤ exp (-log 2) := by
        rw [exp_neg,exp_log (by norm_num)]
        simp only [risk_append,risk,mul_zero,add_zero,mul_one] at e
        linarith [risk_nonneg r u.reverse]
      have j : 1≤score u.reverse := by
        have := exp_le_exp.mp l
        by_contra! f
        nlinarith
      rw [score_fall]
      have t : factor (log 2) u.reverse≤factor r u.reverse :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) a)
      simp only [risk,mul_zero,add_zero,mul_one]
      exact ⟨by linarith,add_le_add d t⟩
    rw [score_rise]
    simp only [risk,mul_zero,add_zero]
    exact ⟨by linarith [kappa_bounds.1],d⟩

theorem small_budget {r : ℝ} (b : 0<r) (c : r≤log 2) {w : Word}
    (h : risk r w≤1/2) : budget 2 (fun _ => True) w := by
  refine ⟨?_,?_,trivial⟩
  · rintro p u rfl
    exact (score_iff p).mp (small_end b c ((risk_prefix ..).trans h)).1
  have a := (small_end b c h).2
  have m := mul_lt_mul_of_pos_right
    (show risk (log 2) w+1 < 2 by linarith)
    (show 0<(3:ℝ)^ones w by positivity)
  rw [risk_exact] at m
  have f : (C w:ℝ)<2*3^ones w := (lt_add_of_pos_right _ (by positivity)).trans m
  exact_mod_cast f

end

end CollatzAnalysis.Survival
