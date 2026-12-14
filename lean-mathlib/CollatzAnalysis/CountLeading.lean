import CollatzAnalysis.FourthLayer

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Read the leading coefficient from a constant difference

The natural parameter of a counting function and a
rational polynomial argument use different forward
difference operators. Compare their iterates directly.
-/

theorem eval_diff {f : ℕ → ℚ} {N : ℕ} {P : Polynomial ℚ}
    (p : ∀ n : ℕ, P.eval (n:ℚ) = f (N+n)) (e n : ℕ) :
    ((fwdDiff (1:ℚ))^[e] P.eval) (n:ℚ) = diff e f (N+n) := by
  induction e generalizing n with
  | zero => exact p n
  | succ e ih =>
    rw [Function.iterate_succ_apply',fwdDiff,diff_step,← Nat.cast_add_one,ih,ih,Nat.add_assoc]

theorem diff_beyond {f : ℕ → ℚ} {N : ℕ} {P : Polynomial ℚ}
    (p : ∀ n : ℕ, P.eval (n:ℚ)=f (N+n)) {e h : ℕ}
    (l : P.natDegree < e) (u : N≤h) : diff e f h = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [← eval_diff p,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt l]
  rfl

theorem diff_leading {f : ℕ → ℚ} {N : ℕ} {P : Polynomial ℚ}
    (p : ∀ n : ℕ, P.eval (n:ℚ)=f (N+n)) :
    diff P.natDegree f N = P.leadingCoeff * (P.natDegree.factorial:ℚ) := by
  have eq := eval_diff p P.natDegree 0
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial,Nat.add_zero] at eq
  rw [← eq]
  simp

theorem leading_from_diff {f : ℕ → ℚ} {N e : ℕ} {a : ℚ}
    (ne : a≠0) (p : ∀ h, N≤h → diff e f h=a) :
    ∃ P : Polynomial ℚ, P.natDegree=e ∧ P.leadingCoeff=a/e.factorial ∧
      ∀ n : ℕ, P.eval (n:ℚ)=f (N+n) := by
  have z : ∀ h, N≤h → diff (e+1) f h=0 := by
    intro h l
    rw [diff_step,p _ (by omega),p h l,sub_self]
  let P := formula e N f
  have t : ∀ n : ℕ, P.eval (n:ℚ)=f (N+n) := formula_eval z
  have u : P.natDegree=e := by
    apply le_antisymm (formula_degree ..)
    by_contra! l
    exact ne ((p N le_rfl).symm.trans (diff_beyond t l le_rfl))
  refine ⟨P,u,?_,t⟩
  have w := diff_leading t
  rw [u,p N le_rfl] at w
  exact (eq_div_iff (by exact_mod_cast (Nat.factorial_pos e).ne')).mpr w.symm

end

end CollatzAnalysis.Collisions
