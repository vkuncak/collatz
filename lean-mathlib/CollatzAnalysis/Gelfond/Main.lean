/-
Adapted from Lee Marshall, collatz-m-cycles, Collatz/Gelfond/Main.lean.
https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond/Main.lean
Apache License 2.0. See LICENSE, NOTICE and README.md in this directory.
Local changes for Lean 4.37.0-rc1: namespace, imports and compatibility edits.
Only the proof through effMeasure100 is retained.
-/
module

public import CollatzAnalysis.Gelfond.Params

/-!
# The explicit logarithm estimate at exponent 10¹⁰⁰

The proof below only uses the Gelfond estimates. The upstream local-minimum
application and its large computational inputs are omitted.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzAnalysis.Gelfond

/-- The effective measure at `10^100`. -/
def EffMeasure100 : Prop :=
  ∀ p K : ℕ, 10 ^ 100 ≤ K →
    Real.exp (-((K : ℝ) / 2 ^ 80)) < |(p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|

/-- **L9.** The concrete parameters satisfy every inequality of `Setup`. -/
theorem setup_exists {p K : ℕ} (hK : 10 ^ 100 ≤ K) (hpK : K ≤ p ∧ p ≤ 2 * K) :
    ∃ S : Setup, S.p = p ∧ S.K = K ∧ S.δ = Real.exp (-((K : ℝ) / 2 ^ 80)) :=
  Params.setup_exists' hK hpK

/-- **L10.** The effective measure for `p log 2 − K log 3`, `K ≥ 10^100`. -/
theorem effMeasure100 : EffMeasure100 := by
  intro p K hK
  have hK1 : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by norm_num)) hK
  by_contra hcon
  push Not at hcon
  have hcon' : |Lam p K| ≤ Real.exp (-((K : ℝ) / 2 ^ 80)) := hcon
  by_cases hr : K ≤ p ∧ p ≤ 2 * K
  · obtain ⟨S, hp, hK', hδ⟩ := setup_exists hK hr
    apply gelfond_core S
    rw [hp, hK', hδ]
    exact hcon'
  · have h3 := one_third_le_abs_lam_of_range (p := p) hK1 (by omega)
    have hKR : (10 : ℝ) ^ 100 ≤ K := by exact_mod_cast hK
    have hexp : Real.exp (-((K : ℝ) / 2 ^ 80)) < 1 / 3 := by
      have h1 : Real.exp (-((K : ℝ) / 2 ^ 80)) ≤ Real.exp (-2) := by
        apply Real.exp_le_exp.mpr
        have h22 : (2 : ℝ) ≤ (K : ℝ) / 2 ^ 80 := by
          rw [le_div_iff₀ (by positivity)]
          have : (2 : ℝ) * 2 ^ 80 ≤ 10 ^ 100 := by norm_num
          linarith
        linarith
      have h2 : Real.exp (-2) < 1 / 3 := by
        rw [Real.exp_neg]
        have h3 := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
        rw [inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
        norm_num
        linarith
      linarith
    linarith

end CollatzAnalysis.Gelfond
