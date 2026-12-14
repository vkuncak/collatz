import CollatzAnalysis.PositiveTail

/-!
# What can longer inverse paths add?

For a monotone observable, the improvement in the maximum
over two branches is at most the sum of the improvements
in the branches separately. The statement is pointwise,
even when both branches improve at exactly the same roots.

Averaging gives a comparison between different **deadlines**.
We can apply it to either excess height or a threshold test.
-/

namespace CollatzAnalysis.Visits

open Collatz.FirstRows Real Filter Topology

noncomputable def observe (f : ℝ → ℝ) (t : ℕ) := average t (fun i => f (U t i))

theorem average_sub (t : ℕ) (f g : ℕ → ℝ) :
    average t (fun y => f y - g y) = average t f - average t g := by
  simp only [average,Finset.sum_sub_distrib,sub_div]

theorem U_mono (i : ℕ) : Monotone (fun t => U t i) :=
  monotone_nat_of_le_succ (fun t => U_le_next t i)

private theorem improvement {c a b A B : ℝ} (p : a≤A) (q : b≤B) :
    max c (max A B) - max c (max a b) ≤ (A-a) + (B-b) := by
  simp only [sub_le_iff_le_add,max_le_iff]
  have h := le_max_left c (max a b)
  have i := (le_max_left a b).trans (le_max_right c _)
  have j := (le_max_right a b).trans (le_max_right c _)
  constructor
  · linarith
  constructor <;> linarith

theorem average_periodic {i j : ℕ} (r : i≤j) (f : ℕ → ℝ)
    (p : ∀ z, f (3^i+z)=f z) : average j f = average i f := by
  have mult (m y : ℕ) : f (3^i*m+y)=f y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,Nat.add_comm (3^i*m),Nat.add_assoc,p,ih]
  induction j, r using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have a (z : ℕ) : f (3^k+z)=f z := by
      obtain ⟨m,d⟩ := Nat.pow_dvd_pow 3 h
      rw [d,mult]
    rw [← ih,average,average,Nat.pow_succ,sum_triple _ _ a,pow_succ]
    field_simp

theorem branch_change {f : ℝ → ℝ} (hf : Monotone f) {t u : ℕ} (le : t≤u) :
    observe f (u+1) - observe f (t+1) ≤
    (observe (fun z => f (z/2)) u - observe (fun z => f (z/2)) t) +
    (observe (fun z => f (3*z/2)) u - observe (fun z => f (3*z/2)) t)/3 := by
  let a := fun z => f (z/2)
  let b := fun z => f (3*z/2)
  have at_root (i : ℕ) :
      f (U (u+1) i) - f (U (t+1) i) ≤
      (a (U u (2*i)) - a (U t (2*i))) +
        (if i%3=2 then b (U u (prior i))-b (U t (prior i)) else 0) := by
    have h := U_mono (2*i) le
    have k := U_mono (prior i) le
    unfold a b
    rw [U_step,U_step]
    simp only [hf.map_max]
    split
    · exact improvement (hf (by gcongr)) (hf (by gcongr))
    simpa using improvement (c:=f 1) (a:=f (U t (2*i)/2))
      (A:=f (U u (2*i)/2)) (hf (by gcongr)) (le_refl (f 0))
  have ev := average_periodic (Nat.succ_le_succ le) (fun y => a (U t (2*y))) (by
    intro z
    dsimp
    rw [show 2*(3^(t+1)+z)=3^t*6+2*z by rw [Nat.pow_succ]; omega,
      ← U_mod t (3^t*6+2*z),Nat.add_comm (3^t*6),Nat.add_mul_mod_self_left,U_mod])
  have od := average_periodic (Nat.succ_le_succ le)
    (fun y => if y%3=2 then b (U t (prior y)) else 0) (by
    intro z
    dsimp
    rw [show (3^(t+1)+z)%3=z%3 by rw [Nat.pow_succ]; omega,
      show prior (3^(t+1)+z)=prior z+3^t*2 by unfold prior; rw [Nat.pow_succ]; omega,
      ← U_mod t (prior z+3^t*2),Nat.add_mul_mod_self_left,U_mod])
  have sl := average_periodic (Nat.succ_le_succ le) (fun i => f (U (t+1) i)) (by
    intro z
    dsimp
    rw [U,Nat.add_comm (3^(t+1)) z,profile_period,U])
  have eq (i : ℕ) :
      (if i%3=2 then b (U u (prior i))-b (U t (prior i)) else 0) =
      (if i%3=2 then b (U u (prior i)) else 0) -
      (if i%3=2 then b (U t (prior i)) else 0) := by split <;> simp
  have d := average_le (t:=u+1) at_root
  simp only [eq,average_add,average_sub,sl,ev,od,average_even,average_odd] at d
  unfold observe
  rw [sub_div]
  exact d

theorem excess_change {t u : ℕ} (le : t≤u) (s : ℝ) :
    excess (u+1) s - excess (t+1) s ≤
    (excess u (2*s) - excess t (2*s))/2 +
    (excess u (2*s/3) - excess t (2*s/3))/2 := by
  have h := branch_change (f:=fun z => max (z-s) 0)
    (fun _ _ e => max_le_max (sub_le_sub_right e _) le_rfl) le
  have a (z : ℝ) : max (z/2-s) 0 = 1/2*max (z-2*s) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),mul_zero]
    congr 1; ring
  have b (z : ℝ) : max (3*z/2-s) 0 = 3/2*max (z-2*s/3) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤3/2),mul_zero]
    congr 1; ring
  simp only [observe,b] at h
  simp only [a,average_scale] at h
  unfold excess
  linarith only [h]

theorem chance_change {t u : ℕ} (le : t≤u) (s : ℝ) :
    chance (u+1) s - chance (t+1) s ≤
    chance u (2*s) - chance t (2*s) +
    (chance u (2*s/3) - chance t (2*s/3))/3 := by
  have h := branch_change (f:=fun z => if s<z then (1:ℝ) else 0)
    (by intro x y h; dsimp only; split_ifs <;> linarith) le
  have a (z : ℝ) : s<z/2 ↔ 2*s<z := by constructor <;> intro <;> linarith
  have b (z : ℝ) : s<3*z/2 ↔ 2*s/3<z := by constructor <;> intro <;> linarith
  simp only [observe,b] at h
  simp only [a] at h
  exact h

/-!
## One comparison after logarithmic scaling

We write $s=e^x$. Both $s E_t(s)$ and $s^2 P_t^>(s)$
obey the same comparison for changes between deadlines.
Here $P_t^>$ is the fraction of roots admitting a path
with multiplier strictly greater than $s$.
-/

noncomputable def transfer (f : ℝ → ℝ) (x : ℝ) :=
  (f (x+log 2) + 3*f (x-log (3/2)))/4

structure Front (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  range (t : ℕ) (x : ℝ) : 0≤f t x ∧ f t x ≤ 1
  low (t : ℕ) (x : ℝ) : f t x ≤ 2*exp x
  initial (x : ℝ) (p : 0≤x) : f 0 x = 0
  step (t : ℕ) (x : ℝ) (p : 0≤x) : f (t+1) x ≤ transfer (f t) x
  change {t u : ℕ} (le : t≤u) (x : ℝ) :
    f (u+1) x - f (t+1) x ≤ transfer (fun y => f u y - f t y) x
  mono (x : ℝ) : Monotone (fun t => f t x)
  limit (x : ℝ) : Tendsto (fun t => f t x) atTop (𝓝 (g x))

noncomputable def area (t : ℕ) (x : ℝ) := exp x * excess t (exp x)
noncomputable def roots (t : ℕ) (x : ℝ) := exp x ^ 2 * chance t (exp x)
noncomputable def rootLimit (x : ℝ) := exp x ^ 2 * P (exp x)

theorem area_front : Front area scaled := by
  constructor
  · intro t x
    unfold area
    exact ⟨mul_nonneg (exp_pos x).le (excess_nonneg _ _),
      by simpa [mul_one_div,(exp_pos x).ne'] using
        mul_le_mul_of_nonneg_left (excess_bound t (exp_pos x)) (exp_pos x).le⟩
  · intro t x
    rw [area,mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((excess_coeff t (exp_pos x).le).trans
      ((whole.coeff_le t).trans constant_bound.2)) (exp_pos x).le
  · intro x p
    have h := one_le_exp_iff.mpr p
    simp [area,excess,U,profile,max_eq_right (sub_nonpos.mpr h),average]
  · intro t x p
    have h := mul_le_mul_of_nonneg_left (excess_step (one_le_exp_iff.mpr p) t) (exp_pos x).le
    unfold transfer area
    rw [exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<2),exp_log (by norm_num : (0:ℝ)<3/2),
      mul_comm (exp x) 2,show exp x/(3/2)=2*exp x/3 by ring]
    linarith only [h]
  · intro t u le x
    have h := mul_le_mul_of_nonneg_left (excess_change le (exp x)) (exp_pos x).le
    unfold transfer area
    dsimp only
    rw [exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<2),exp_log (by norm_num : (0:ℝ)<3/2),
      mul_comm (exp x) 2,show exp x/(3/2)=2*exp x/3 by ring]
    linarith only [h]
  · intro x t u h
    exact mul_le_mul_of_nonneg_left (excess_mono _ h) (exp_pos x).le
  exact fun x => (excess_limit (exp_pos x).le).const_mul (exp x)

theorem roots_front : Front roots rootLimit := by
  constructor
  · intro t x
    unfold roots
    exact ⟨mul_nonneg (sq_nonneg _) (chance_bounds _ _).1,
      by simpa [mul_one_div,(exp_pos x).ne'] using
        mul_le_mul_of_nonneg_left (chance_bound t (exp_pos x)) (sq_nonneg (exp x))⟩
  · intro t x
    unfold roots
    have p := exp_pos x
    rcases le_total (exp x) 1 with h|h
    · nlinarith only [p,h,mul_le_mul_of_nonneg_left (chance_bounds t (exp x)).2 (sq_nonneg (exp x))]
    have l := mul_le_mul_of_nonneg_left (chance_bound t p) (sq_nonneg (exp x))
    field_simp at l
    linarith
  · intro x p
    have h := (one_le_exp_iff.mpr p).not_gt
    simp [roots,chance,U,profile,h,average]
  · intro t x p
    have h := mul_le_mul_of_nonneg_left (chance_step (one_le_exp_iff.mpr p) t) (sq_nonneg (exp x))
    unfold transfer roots
    rw [exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<2),exp_log (by norm_num : (0:ℝ)<3/2),
      mul_comm (exp x) 2,show exp x/(3/2)=2*exp x/3 by ring]
    linarith only [h]
  · intro t u le x
    have h := mul_le_mul_of_nonneg_left (chance_change le (exp x)) (sq_nonneg (exp x))
    unfold transfer roots
    dsimp only
    rw [exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<2),exp_log (by norm_num : (0:ℝ)<3/2),
      mul_comm (exp x) 2,show exp x/(3/2)=2*exp x/3 by ring]
    linarith only [h]
  · intro x t u h
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply average_increasing (f:=fun z => if exp x<z then 1 else 0) _ h
    intro a b le
    dsimp only
    split_ifs <;> linarith
  exact fun x => (chance_limit _).const_mul _

end CollatzAnalysis.Visits
