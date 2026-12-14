import CollatzAnalysis.DropFractions

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# A length obstruction for two normalized sums of drops

Write P(n) for values made from one by n-1 steps
x ↦ 1 + 2 (2/3)^k x. Their length n is unique.
If X and Y are such values with X = 3^e Y, e > 0,
then either the length of X is that of Y plus e,
or both of these candidate lengths are at least four.
-/

inductive DropSum : ℕ → ℚ → Prop where
  | one : DropSum 1 1
  | step {n x} (k : ℕ) (p : DropSum n x) : DropSum (n+1) (1+2*decay^k*x)

theorem drop_odd {n x} (p : DropSum n x) : oddThird x := by
  induction p with
  | one => exact odd_one
  | step k _ ih => exact odd_step ih k

theorem drop_bounds {n x} (p : DropSum n x) : 0<n ∧ 1≤x ∧ x+1≤2^n := by
  induction p with
  | one => norm_num
  | @step n x k _ ih =>
    obtain ⟨_,l,u⟩ := ih
    have s := pow_le_one₀ decay_pos.le decay_le (n:=k)
    have t := mul_le_of_le_one_left (show 0≤x by linarith) s
    have z := decay_pos
    have : 0 < x := by linarith
    have kx : 0 < 2*decay^k*x := by positivity
    rw [pow_succ]
    exact ⟨Nat.succ_pos _,by linarith,by linarith⟩

theorem step_larger {n x} (p : DropSum n x) (k : ℕ) : 1 < 1+2*decay^k*x := by
  have z := decay_pos
  have l : 0 < x := lt_of_lt_of_le (by norm_num) (drop_bounds p).2.1
  exact lt_add_of_pos_right _ (by positivity)

theorem drop_unique {n m x y} (p : DropSum n x) (q : DropSum m y)
    (e : x=y) : n=m := by
  induction p generalizing m y with
  | one =>
    cases q with
    | one => rfl
    | step k r => exact ((step_larger r k).ne e).elim
  | step k r ih =>
    cases q with
    | one => exact ((step_larger r k).ne' e).elim
    | step l s =>
      exact congrArg Nat.succ (ih s (step_unique (drop_odd r) (drop_odd s) e).2)

theorem drop_nine {n x} (p : DropSum n x) : x≠9 := by
  induction p with
  | one => norm_num
  | step k r ih =>
    intro e
    have t : (9:ℚ) = 1 + 2*decay^2*9 := by norm_num [decay]
    exact ih (step_unique (drop_odd r) odd_nine (e.trans t)).2

theorem drop_four {n x} (p : DropSum n x) (s : 9≤x) : 4≤n := by
  have u := (drop_bounds p).2.2
  by_contra! l
  have e := pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) (show n≤3 by omega)
  linarith

theorem drop_one {n x} (p : DropSum n x) (l : n≤1) : x=1 := by
  have u := drop_bounds p
  have e := pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) l
  linarith

theorem drop_gap_one {n m x y} (p : DropSum n x) (q : DropSum m y)
    (e : x = 3*y) (ne : n≠m+1) : 4≤n ∧ 4≤m+1 := by
  cases q with
  | one =>
    have z := drop_unique p (DropSum.step 0 .one) (by rw [e]; norm_num)
    exact (ne z).elim
  | @step m y k r =>
    cases k with
    | zero =>
      simp at e
      have u := drop_bounds r
      refine ⟨drop_four p (by linarith),?_⟩
      by_contra! l
      have a := drop_one r (by omega)
      exact drop_nine p (by linarith)
    | succ k =>
      apply (ne _).elim
      apply drop_unique p (DropSum.step 0 (DropSum.step k r))
      rw [e,pow_succ,decay]
      ring

theorem drop_gap {n m x y} (p : DropSum n x) (q : DropSum m y)
    {e : ℕ} (pos : 0<e) (eq : x=3^e*y) (ne : n≠m+e) : 4≤n ∧ 4≤m+e := by
  by_cases one : e=1
  · subst e
    rw [pow_one] at eq
    exact drop_gap_one p q eq ne
  have v := drop_bounds q
  have s := pow_le_pow_right₀ (show (1:ℚ)≤3 by norm_num) (show 2≤e by omega)
  have z : 9≤x := by
    rw [eq]
    exact le_trans (by norm_num : (9:ℚ)≤3^2*1) (mul_le_mul s v.2.1 (by norm_num) (by positivity))
  refine ⟨drop_four p z,?_⟩
  by_contra! l
  obtain rfl : e=2 := by omega
  have a := drop_one q (by omega)
  apply drop_nine p
  rw [eq,a]
  norm_num

end

end CollatzAnalysis.Collisions
