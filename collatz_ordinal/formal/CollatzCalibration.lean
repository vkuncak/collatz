import CollatzArithmetic
import Jech.Chapter02.ArithmeticExercises

/-! Exact power-of-two first hitting times, on internal finite ordinals. -/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem power_two_positive {k : V} (hk : k ∈ˢ (omega : V)) :
    Positive (ordinalPower (two : V) k) :=
  ⟨ordinalPower_mem_omega two_mem_omega hk,
    ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero (ordinal_natural hk)⟩

theorem power_two_succ {k : V} (hk : k ∈ˢ (omega : V)) :
    ordinalPower (two : V) (vsucc k) = ordinalMul two (ordinalPower two k) := by
  rw [ordinalPower_succ _ (ordinal_natural hk),
    ordinalMul_comm_finite (power_two_positive hk).1 two_mem_omega]

theorem ordinary_power_two_succ {k : V} (hk : k ∈ˢ (omega : V)) :
    ordinary (ordinalPower (two : V) (vsucc k)) = ordinalPower two k := by
  rw [power_two_succ hk, ordinary_two_mul (power_two_positive hk).1]

theorem power_two_succ_ne_one {k : V} (hk : k ∈ˢ (omega : V)) :
    ordinalPower (two : V) (vsucc k) ≠ one := by
  intro he
  have hev : Even (ordinalPower (two : V) (vsucc k)) := by
    rw [power_two_succ hk]
    exact even_two_mul (power_two_positive hk).1
  exact one_not_even (he ▸ hev)

/-- For every internal natural exponent k, 2^k first reaches one after
exactly k ordinary steps.  This is a first-hit statement, not just a bound. -/
theorem ordinary_power_two_firstHit {k : V} (hk : k ∈ˢ (omega : V)) :
    FirstHit ordinary (ordinalPower (two : V) k) k := by
  apply natural_induction (fun k => FirstHit ordinary (ordinalPower (two : V) k) k) _ _ hk
  · refine ⟨empty_mem_omega, ?_, ?_⟩
    · rw [iterate_zero, ordinalPower_zero]
      rfl
    · intro j hj
      exact (not_mem_empty j hj).elim
  · intro k hk ih
    refine ⟨vsucc_mem_omega hk, ?_, ?_⟩
    · rw [iterate_succ ordinary _ hk, ← iterate_shift ordinary _ hk,
        ordinary_power_two_succ hk]
      exact ih.2.1
    · intro j hj he
      by_cases hz : j = empty
      · rw [hz, iterate_zero] at he
        exact power_two_succ_ne_one hk he
      · have hjw : j ∈ˢ (omega : V) :=
          omega_transitive (vsucc k) j (vsucc_mem_omega hk) hj
        obtain ⟨i, hi, rfl⟩ := natural_is_successor hjw hz
        have hik : i ∈ˢ k := by
          rcases mem_vsucc.mp hj with h | h
          · exact (ordinal_natural hk).transitive (vsucc i) i h (self_mem_vsucc i)
          · exact h ▸ self_mem_vsucc i
        rw [iterate_succ ordinary _ hi, ← iterate_shift ordinary _ hi,
          ordinary_power_two_succ hk] at he
        exact ih.2.2 i hik he

end CollatzOrdinal

#print axioms CollatzOrdinal.ordinary_power_two_firstHit
