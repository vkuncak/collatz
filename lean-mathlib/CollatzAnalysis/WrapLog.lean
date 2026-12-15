import CollatzAnalysis.WrapWeights

/-!
# The cost of the additions

Compare twice the output with the input. The ratio
is at most one on an even step and on a wrap.
Otherwise its logarithm is bounded by
$\log 3+1/(3x)$ using $\log(1+u)\le u$
(`Machine.one_log`). Summing on one lap of $t$ steps
with $r$ genuine rises cancels the endpoint logarithms.
The reciprocal estimate gives $t\log 2<r\log 3+1$.
The bound $e<30/11$ now gives the integer inequality
(`Machine.factor`).
-/

namespace CollatzAnalysis.Machine

open Collatz Finset
noncomputable section

theorem one_log {x : ℕ} (lo : 2^32 < x) (hi : x < 2^63)
    (safe : ¬ Wrap.Stops 64 x) :
    Real.log 2 + Real.log (W x) ≤ Real.log x +
      (Wrap.up x:ℝ)*Real.log 3 + oddWt x/3 := by
  have p : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have a : 2^32 < W x := Wrap.lower_limit safe 1
  have q : 0 < (W x:ℝ) := by exact_mod_cast (show 0 < W x by omega)
  have ⟨u,_,v⟩ := Wrap.up_le hi
  rw [← Real.log_mul (by norm_num) q.ne']
  by_cases rise : Wrap.up x = 1
  · have o : x%2 = 1 := by omega
    rw [rise,Nat.pow_one] at v
    have s : 2*(W x:ℝ) ≤ 3*x+1 := by exact_mod_cast v
    have k := Real.log_le_sub_one_of_pos (show 0 < 2*(W x:ℝ)/(3*x) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) p.ne'] at k
    have m : 2*(W x:ℝ)/(3*x) - 1 ≤ (1/(x:ℝ))/3 := by
      field_simp
      linarith only [s]
    rw [rise, Nat.cast_one,one_mul,oddWt,ite_eq_left o,wt]
    linarith only [k,m]
  · have r : Wrap.up x = 0 := by omega
    rw [r,Nat.pow_zero,one_mul,Nat.add_zero] at v
    have s : 2*(W x:ℝ) ≤ x := by exact_mod_cast v
    have m : 0 ≤ oddWt x := by unfold oddWt;split;exact wt_nonneg x;exact le_rfl
    rw [r,Nat.cast_zero,zero_mul]
    linarith only [m,Real.log_le_log (by positivity) s]

theorem across {x : ℕ} (hi : x < 2^63) (safe : ¬ Wrap.Stops 64 x) (t : ℕ) :
    (t:ℝ)*Real.log 2 + Real.log (orbit W t x) ≤ Real.log x +
      (Wrap.rises t x:ℝ)*Real.log 3 + line oddWt t x/3 := by
  induction t generalizing x with
  | zero => simp [line,orbit,Wrap.rises]
  | succ t ih =>
    have b : ¬ Wrap.Stops 64 (W x) := fun ⟨i,a⟩ => safe ⟨i+1,a⟩
    have p := ih Wrap.lower b
    have q := one_log (x:=x) (Wrap.lower_limit safe 0) hi safe
    rw [orbit, Wrap.rises,Nat.cast_succ,Nat.cast_add]
    have eq : line oddWt (t+1) x = line oddWt t (W x) + oddWt x := by
      unfold line
      rw [sum_range_succ']
      simp only [orbit]
    rw [eq]
    change _ + Real.log (orbit W t (W x)) ≤ _ + (_ + (Wrap.rises t (W x):ℝ))*_ + _
    linarith only [p,q]

theorem corrected {t x : ℕ} (c : Lap t x) :
    (t:ℝ)*Real.log 2 < (Wrap.rises t x:ℝ)*Real.log 3 + 1 := by
  have hi : x < 2^63 := (c.band 0).2
  have a := across hi c.bad t
  rw [c.closed] at a
  have b : line oddWt t x < 3 := reciprocal c
  linarith only [a,b]

theorem factor {t x : ℕ} (c : Lap t x) :
    11*2^t < 30*3^(Wrap.rises t x) := by
  have h := corrected c
  have l := Real.exp_lt_exp.mpr h
  rw [Real.exp_add,← Real.log_pow,← Real.log_pow,Real.exp_log (by positivity),
    Real.exp_log (by positivity)] at l
  have m := mul_lt_mul_of_pos_left Real.exp_one_lt_d9
    (show (0:ℝ)<3^Wrap.rises t x by positivity)
  have a : (11:ℝ)*2^t < 30*3^Wrap.rises t x := by
    linarith only [l,m,show (0:ℝ)<3^Wrap.rises t x by positivity]
  exact_mod_cast a

end
end CollatzAnalysis.Machine