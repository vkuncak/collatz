import CollatzAnalysis.StreamPayments

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# Paying for every lag

Choose $a$ with $(1+z)^8\le(3za)^5$. At $z\ge1$,
for each $j$ the total of the coefficients over $i$
is at most twice the largest one, hence at most $2a^j$.
The term $j=0$ costs only one. We allow two there as well.
-/

variable {z a : ℝ}

theorem biggest (p : 1≤z) (q : 0≤a) (h : (1+z)^8≤(3*z*a)^5) (j : ℕ) :
    due z (capacity j) j≤a^j := by
  have g : 0<z := by linarith
  rw [due,div_le_iff₀ (by positivity),mul_comm,← mul_pow]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (by positivity)
  rw [← pow_mul,← pow_mul,mul_comm j 5,pow_mul (3*z*a)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h j)
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by linarith)
  unfold capacity
  omega

theorem price_sum (p : 1≤z) (i j : ℕ) :
    ∑ k ∈ range (i+1), due z k j ≤ 2*due z i j := by
  have g : 0<z := by linarith
  induction i with
  | zero =>
    rw [sum_range_succ,sum_range_zero,zero_add]
    have : 0≤due z 0 j := by unfold due;positivity
    linarith
  | succ i ih =>
    rw [sum_range_succ]
    have h : 2*due z i j≤due z (i+1) j := by
      rw [due,due,pow_succ',← mul_div_assoc]
      gcongr
      linarith
    linarith

theorem per_rise (p : 1≤z) (q : 0≤a) (h : (1+z)^8≤(3*z*a)^5) (d r j : ℕ) :
    ∑ i ∈ range (capacity j+1), due z i j * quota z (d+i) (r-j)
       ≤ 2 * (a^j * quota z d (r-j)) := by
  have g : 0<z := by linarith
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((price_sum p (capacity j) j).trans (mul_le_mul_of_nonneg_left
      (biggest p q h j) (by norm_num))) (quota_nonneg g ..))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (rows_down g _ (Nat.le_add_right d i))
  unfold due
  positivity

theorem smooth_floor (p : 1≤z) (q : 0≤a) (h : (1+z)^8≤(3*z*a)^5) (d r : ℕ) :
    wins z d/2 ≤ smooth a (quota z d) r := by
  have g : 0<z := by linarith
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,smooth,mul_sum]
  exact (ledger g d r).trans (sum_le_sum fun j _ => per_rise p q h d r j)

theorem fixed_share (p : 1≤z) (q : 0≤a) (t : a≤1) (h : (1+z)^8≤(3*z*a)^5) (d r : ℕ) :
    (1-a)*(wins z d/2)≤quota z d r := by
  have g : 0<z := by linarith
  have l (n : ℕ) : wins z d/2≤smooth 0 (smooth a (quota z d)) (0+n) := by
    have e (m : ℕ) : smooth 0 (smooth a (quota z d)) m = smooth a (quota z d) m := by
      cases m with
      | zero => simp [smooth]
      | succ m => rw [smooth_step,zero_mul,add_zero]
    rw [e,zero_add]
    exact smooth_floor p q h d n
  simpa using transfer q le_rfl t (by norm_num) (quota_nonneg g d) (trits_down g d) l r

end

end CollatzAnalysis.Extra
