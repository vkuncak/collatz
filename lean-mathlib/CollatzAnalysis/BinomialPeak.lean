import CollatzAnalysis.BinomialExpansion

/-!
# An elementary bound for a single binomial mass

At $4m$ steps, a mode of the distribution with weights
$1/4,3/4$ is $3m$. Four more steps multiply this peak by a
rational function of $m$. Squaring its ratio gives a short
induction. At intervening lengths the largest mass cannot
increase, since each new entry is an average of old entries.

This estimate uses no central limit theorem.
-/

namespace CollatzAnalysis.Visits

open Real

theorem mass_rise (n k : ℕ) : mass (n+1) (k+1) =
    mass n k * (3*((n:ℝ)+1)/(4*(k+1))) := by
  have h : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*(k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [mass,mass,pow_succ,pow_succ]
  field_simp
  linear_combination h.symm

theorem mass_fall {n k : ℕ} (h : k≤n) : mass (n+1) k =
    mass n k * (((n:ℝ)+1)/(4*(n+1-k))) := by
  have e : (n.choose k:ℝ)*(n+1) = ((n+1).choose k:ℝ)*(n+1-k) := by
    have u := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub (by omega : k≤n+1)] at u
    exact u
  have d : 0 < (n:ℝ)+1-k := by
    have : (k:ℝ)≤n := by exact_mod_cast h
    linarith
  rw [mass,mass,pow_succ]
  field_simp
  linear_combination e.symm

theorem adjacent (n k : ℕ) :
    mass n (k+1) * (k+1) = mass n k * (3*((n:ℝ)-k)) := by
  have h : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*(k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [Nat.choose_succ_succ,Nat.cast_add] at h
  rw [mass,mass,pow_succ]
  field_simp
  linear_combination -h

theorem four_mode (m k : ℕ) : mass (4*m) k ≤ mass (4*m) (3*m) := by
  rcases le_total k (3*m) with a|a
  · induction a using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k h ih =>
      apply le_trans _ ih
      have c := adjacent (4*m) k
      push_cast at c
      have b : (k:ℝ) + 1 ≤ 3*m := by exact_mod_cast (show k+1≤3*m from h)
      apply le_of_mul_le_mul_right _ (by positivity : 0<(k:ℝ)+1)
      rw [c]
      exact mul_le_mul_of_nonneg_left (by linarith) (mass_nonneg ..)
  induction k, a using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    apply le_trans _ ih
    have c := adjacent (4*m) k
    push_cast at c
    have b : 3*(m:ℝ) ≤ k := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (by positivity : 0<(k:ℝ)+1)
    rw [c]
    exact mul_le_mul_of_nonneg_left (by linarith) (mass_nonneg ..)

noncomputable def fourRatio (m : ℝ) :=
  9*(4*m+1)*(4*m+2)*(4*m+3)/(64*(3*m+1)*(3*m+2)*(m+1))

theorem four_next (m : ℕ) : mass (4*(m+1)) (3*(m+1)) =
    mass (4*m) (3*m) * fourRatio m := by
  rw [show 4*(m+1)=4*m+3+1 by omega,show 3*(m+1)=3*m+3 by omega,
    mass_fall (by omega : 3*m+3≤4*m+3),mass_rise,mass_rise,mass_rise,fourRatio]
  push_cast
  rw [show (4*(m:ℝ)+3+1)-(3*m+3)=m+1 by ring]
  field_simp
  ring

theorem four_decay {m : ℝ} (p : 0≤m) : fourRatio m ^ 2 * (m+2) ≤ m+1 := by
  rw [fourRatio,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← sub_nonneg]
  ring_nf
  positivity

theorem four_bound (m : ℕ) : mass (4*m) (3*m)^2 * (m+1) ≤ 1 := by
  induction m with
  | zero => norm_num [mass]
  | succ m ih =>
    rw [four_next,mul_pow]
    push_cast
    rw [show (m:ℝ)+1+1=m+2 by ring,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (four_decay (by positivity)) (sq_nonneg _)).trans ih

theorem mass_after {m n : ℕ} (p : 4*m≤n) (k : ℕ) :
    mass n k ≤ mass (4*m) (3*m) := by
  induction n, p using Nat.le_induction generalizing k with
  | base => exact four_mode _ _
  | succ n _ ih =>
    cases k with
    | zero =>
      rw [mass_zero]
      linarith [ih 0,mass_nonneg n 0]
    | succ k =>
      rw [mass_step]
      linarith [ih k,ih (k+1)]

theorem mass_bound (n k : ℕ) : mass n k ≤ 2 / √((n:ℝ)+1) := by
  let m := n/4
  have a : 4*m≤n := by unfold m; omega
  have b : (n:ℝ)+1 ≤ 4*(m+1) := by
    exact_mod_cast (by unfold m; omega : n+1≤4*(m+1))
  apply (mass_after a k).trans
  rw [le_div_iff₀ (by positivity)]
  have c := mul_le_mul_of_nonneg_left b (sq_nonneg (mass (4*m) (3*m)))
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith [four_bound m]

end CollatzAnalysis.Visits
