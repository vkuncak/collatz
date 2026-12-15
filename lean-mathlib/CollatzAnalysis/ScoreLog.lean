import CollatzAnalysis.ScoreCharge

/-!
# A uniform bound for the exact multiplier

The factor ignored by the parity multiplier at an odd input
is $1+1/(3x)$. Its logarithm is at most $1/(3x)$.
We sum only over odd inputs. The estimate for distinct paths
uses no computation of an initial interval.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset Real

theorem single_log {x : ℕ} (p : 0 < x) :
    log 2 + log (T x) ≤ log x + (x%2:ℕ)*log 3 + odd x / 3 := by
  have q : (0:ℝ) < x := by exact_mod_cast p
  have u : (0:ℝ) < T x := by exact_mod_cast T_pos p
  rw [← log_mul (by norm_num) u.ne']
  by_cases h : x%2=0
  · rw [even_step h,h,odd,h,ite_eq_right (by decide)]
    simp
  have d : x%2=1 := by omega
  have r := log_le_sub_one_of_pos (show (0:ℝ) < (3*x+1)/(3*x) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) q.ne'] at r
  have v : (3*(x:ℝ)+1)/(3*x) - 1 = weight x / 3 := by
    unfold weight
    field_simp
    ring
  rw [v] at r
  rw [odd_step d,d,Nat.cast_one,one_mul,odd,d,ite_eq_left rfl]
  linarith only [r]

theorem product_log {x : ℕ} (p : 0 < x) (t : ℕ) :
    (t:ℝ)*log 2 + log (walk t x) ≤ log x + oddCount t x*log 3 + path odd t x / 3 := by
  induction t generalizing x with
  | zero => simp [walk,orbit,path,oddCount]
  | succ t ih =>
    rw [path_head,show walk (t+1) x = walk t (T x) from rfl,oddCount,Nat.cast_succ,Nat.cast_add]
    linarith only [single_log p,ih (T_pos p)]

theorem arc_log {n t x : ℕ} (pos : 28 ≤ n) (p : 0 < x)
    (hi : ∀ i < t, 2^(n+4) ≤ walk i x) (sp : BandRecord.Simple t x) :
    log (2^t*(walk t x:ℝ)) ≤ log (3^(oddCount t x)*(x:ℝ)) + (5*allowance n+1/300)/3 := by
  have h : 0 < (walk t x:ℝ) := by exact_mod_cast walk_pos p t
  have b : (0:ℝ) < x := by exact_mod_cast p
  rw [log_mul (by positivity) h.ne',log_mul (by positivity) b.ne',log_pow,log_pow]
  linarith only [cost pos hi sp,product_log p t]

theorem high32 {x t : ℕ} (p : 0 < x) (hi : ∀ i < t, 2^32 ≤ walk i x)
    (sp : BandRecord.Simple t x) :
    2^t*(walk t x:ℝ) < exp 1 * (3^(oddCount t x)*(x:ℝ)) := by
  have q := arc_log (n:=28) (by decide) p hi sp
  have b : (5 * allowance 28 + 1/300)/3 < 1 := by
    rw [allowance,tree28]
    norm_num
  have d := exp_lt_exp.mpr (q.trans_lt (add_lt_add_right b _))
  have s : 0 < (walk t x:ℝ) := by exact_mod_cast walk_pos p t
  rw [exp_log (by positivity),exp_add,exp_log (by positivity),mul_comm _ (exp 1)] at d
  exact d

theorem factor32 {x t : ℕ} (p : 0 < x) (hi : ∀ i < t, 2^32 ≤ walk i x)
    (sp : BandRecord.Simple t x) :
    11*(2^t*walk t x) < 30*(3^(oddCount t x)*x) := by
  have y : 0 < (3:ℝ)^(oddCount t x)*x := by positivity
  have d := mul_lt_mul_of_pos_right exp_one_lt_d9 y
  have b : (11:ℝ)*(2^t*walk t x) < 30*(3^(oddCount t x)*x) := by
    linarith only [high32 p hi sp,y,d]
  exact_mod_cast b

set_option maxRecDepth 4096 in
theorem high63 {x t : ℕ} (p : 0 < x) (hi : ∀ i < t, 2^63 ≤ walk i x)
    (sp : BandRecord.Simple t x) :
    3*(2^t*walk t x) < 4*(3^(oddCount t x)*x) := by
  have q := arc_log (n:=59) (by decide) p hi sp
  have b : (5 * allowance 59 + 1/300)/3 < log (4/3) := by
    rw [allowance,tree59,log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith only [log_two_gt_d9,log_three_lt_d9]
  have d := exp_lt_exp.mpr (q.trans_lt (add_lt_add_right b _))
  have s : 0 < (walk t x:ℝ) := by exact_mod_cast walk_pos p t
  rw [exp_log (by positivity),exp_add,exp_log (by positivity),exp_log (by norm_num)] at d
  have h : (3:ℝ)*(2^t*walk t x) < 4*(3^(oddCount t x)*x) := by linarith only [d]
  exact_mod_cast h

theorem ten_ninths : 1/10 ≤ log (10/9) := by
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (10/9)⁻¹)
  rw [log_inv] at d
  linarith

set_option maxRecDepth 4096 in
theorem high96 {x t : ℕ} (p : 0 < x) (hi : ∀ i < t, 2^96 ≤ walk i x)
    (sp : BandRecord.Simple t x) :
    9*(2^t*walk t x) < 10*(3^(oddCount t x)*x) := by
  have q := arc_log (n:=92) (by decide) p hi sp
  have b : (5 * allowance 92 + 1/300)/3 < log (10/9) := by
    apply lt_of_lt_of_le _ ten_ninths
    rw [allowance,tree92]
    norm_num
  have d := exp_lt_exp.mpr (q.trans_lt (add_lt_add_right b _))
  have s : 0 < (walk t x:ℝ) := by exact_mod_cast walk_pos p t
  rw [exp_log (by positivity),exp_add,exp_log (by positivity),exp_log (by norm_num)] at d
  have h : (9:ℝ)*(2^t*walk t x) < 10*(3^(oddCount t x)*x) := by linarith only [d]
  exact_mod_cast h

end CollatzAnalysis.ScoreBound
