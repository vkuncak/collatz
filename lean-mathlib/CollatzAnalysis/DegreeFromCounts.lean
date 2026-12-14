module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Recognizing a degree from counts at natural arguments

A polynomial positive at all natural arguments has positive
leading coefficient. An upper bound by a second polynomial
then gives the corresponding inequality of degrees.
-/

@[expose] public section

namespace CollatzAnalysis.Collisions

open Filter Polynomial
noncomputable section

theorem positive_leading {P : Polynomial ℚ} (p : ∀ n : ℕ, 0 < P.eval (n:ℚ)) :
    0 < P.leadingCoeff := by
  have e := P.isEquivalent_atTop_lead.symm.comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℚ))
  have a : ∀ᶠ n : ℕ in atTop, 0 < P.leadingCoeff * (n:ℚ)^P.natDegree :=
    e.eventually_pos (Eventually.of_forall p)
  obtain ⟨n,s⟩ := a.exists
  exact pos_of_mul_pos_left s (by positivity)

theorem eval_degree_le {P Q : Polynomial ℚ} (p : ∀ n : ℕ, 0 < P.eval (n:ℚ))
    (e : ∀ n : ℕ, P.eval (n:ℚ) ≤ Q.eval (n:ℚ)) : P.natDegree ≤ Q.natDegree := by
  by_contra! h
  have ne : P≠0 := by
    intro z
    have := p 0
    simp [z] at this
  have lt : Q.degree<P.degree := by
    rw [degree_eq_natDegree ne]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)
  have c : 0 < (P-Q).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt lt]
    exact positive_leading p
  have a : ∀ᶠ x : ℚ in atTop, 0 < (P-Q).eval x := by
    apply (P-Q).isEquivalent_atTop_lead.eventually_pos
    filter_upwards [eventually_gt_atTop (0:ℚ)] with x hx
    exact mul_pos c (pow_pos hx _)
  obtain ⟨n,f⟩ := (tendsto_natCast_atTop_atTop.eventually a).exists
  rw [eval_sub] at f
  exact (not_lt.mpr (e n)) (sub_pos.mp f)

theorem degree_from_bounds {f : ℕ → ℕ} {P : Polynomial ℚ} {r K M a : ℕ}
    (eq : ∀ n : ℕ, P.eval (n:ℚ) = f n)
    (low : ∀ n : ℕ, (n+r).choose r ≤ K*f n)
    (high : ∀ n : ℕ, f n ≤ M*(n+a)^r) :
    P.natDegree = r ∧ 0 < P.leadingCoeff := by
  have pos : ∀ n : ℕ, 0 < P.eval (n:ℚ) := by
    intro n
    rw [eq]
    have u := lt_of_lt_of_le (Nat.choose_pos (by omega : r≤n+r)) (low n)
    exact_mod_cast Nat.pos_of_mul_pos_left u
  refine ⟨le_antisymm ?_ ?_,positive_leading pos⟩
  · let U : Polynomial ℚ := C (M:ℚ) * (X+C (a:ℚ))^r
    have e : ∀ n : ℕ, P.eval (n:ℚ) ≤ U.eval (n:ℚ) := by
      intro n
      simp only [eq,U,eval_mul,eval_C,eval_pow,eval_add,eval_X]
      exact_mod_cast high n
    apply (eval_degree_le pos e).trans
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
  · let L : Polynomial ℚ := (X+C 1)^r
    have a : ∀ n : ℕ, 0 < L.eval (n:ℚ) := by
      intro n
      simp only [L,eval_pow,eval_add,eval_X,eval_C]
      positivity
    have e : ∀ n : ℕ, L.eval (n:ℚ) ≤ (C (↑r.factorial*(K:ℚ)) * P).eval (n:ℚ) := by
      intro n
      simp only [L,eval_pow,eval_add,eval_X,eval_C,eval_mul,eq]
      have u := Nat.pow_le_choose (α:=ℚ) r (n+r)
      rw [show n+r+1-r=n+1 by omega] at u
      have t : ((n+r).choose r : ℚ) ≤ (K:ℚ) * (f n:ℚ) := by exact_mod_cast low n
      have z := (div_le_iff₀ (show 0 < (r.factorial:ℚ) by exact_mod_cast Nat.factorial_pos _)).mp
        (u.trans t)
      simpa only [Nat.cast_add,Nat.cast_one,mul_assoc,mul_left_comm,mul_comm] using z
    have z := (eval_degree_le a e).trans (natDegree_C_mul_le _ _)
    simpa [L] using z

end

end CollatzAnalysis.Collisions
