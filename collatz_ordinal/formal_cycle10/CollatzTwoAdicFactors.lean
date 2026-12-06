import CollatzPhaseSquareBound

/-!
# Internal odd cofactors from independently well-founded halving

Every positive internal finite ordinal is a power of two times an odd
positive cofactor.  Existence is proved by induction on the value being
halved, independently of Collatz dynamics.  The selected witnesses are
internal sets, not host-language naturals or an unbounded orbit search.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem half_succ_two_mul {q : V} (hq : q ∈ˢ (omega : V)) :
    half (vsucc (ordinalMul (two : V) q)) = q :=
  half_unique (vsucc_mem_omega (ordinalMul_mem_omega two_mem_omega hq)) ⟨hq, Or.inr rfl⟩

theorem not_even_succ_two_mul {q : V} (hq : q ∈ˢ (omega : V)) :
    ¬ Even (vsucc (ordinalMul (two : V) q)) := by
  intro he
  change vsucc (ordinalMul two q) = ordinalMul two (half (vsucc (ordinalMul two q))) at he
  rw [half_succ_two_mul hq] at he
  exact natural_ne_vsucc (ordinalMul_mem_omega two_mem_omega hq) he.symm

theorem even_succ_of_not_even {n : V} (hn : n ∈ˢ (omega : V)) (ho : ¬ Even n) :
    Even (vsucc n) := by
  have hq := (half_spec hn).1
  have he : vsucc n = ordinalMul two (vsucc (half n)) :=
    (congrArg vsucc (odd_form hn ho)).trans (two_mul_succ hq).symm
  rw [he]
  exact even_two_mul (vsucc_mem_omega hq)

theorem not_even_succ_of_even {n : V} (hn : n ∈ˢ (omega : V)) (he : Even n) :
    ¬ Even (vsucc n) := by
  have h := not_even_succ_two_mul (half_spec hn).1
  change n = ordinalMul two (half n) at he
  rw [← he] at h
  exact h

theorem even_succ_iff_not_even {n : V} (hn : n ∈ˢ (omega : V)) :
    Even (vsucc n) ↔ ¬ Even n :=
  ⟨fun hs he => not_even_succ_of_even hn he hs, even_succ_of_not_even hn⟩

theorem even_of_not_even_succ {n : V}
    (hn : n ∈ˢ (omega : V)) (ho : ¬ Even (vsucc n)) : Even n := by
  classical
  by_cases h : Even n
  · exact h
  · exact False.elim (ho (even_succ_of_not_even hn h))

theorem even_half_lt {n : V} (hn : Positive n) (he : Even n) : half n ∈ˢ n := by
  have hq := half_positive_of_even hn he
  have hlt := ordinalAdd_lt_of_ne_zero (ordinal_natural hq.1) (ordinal_natural hq.1) hq.2
  rw [← finite_double_eq_add hq.1] at hlt
  change n = ordinalMul two (half n) at he
  rw [← he] at hlt
  exact hlt

theorem finite_power_succ_mul_left {base exponent factor : V}
    (hb : base ∈ˢ (omega : V)) (he : exponent ∈ˢ (omega : V)) (hf : factor ∈ˢ (omega : V)) :
    ordinalMul (ordinalPower base (vsucc exponent)) factor =
      ordinalMul base (ordinalMul (ordinalPower base exponent) factor) := by
  have hp := ordinalPower_mem_omega hb he
  rw [ordinalPower_succ base (ordinal_natural he), ordinalMul_comm_finite hp hb,
    ← ordinalMul_assoc (ordinal_natural hb) (ordinal_natural hp) (ordinal_natural hf)]

theorem three_mul_not_even {a : V} (ha : a ∈ˢ (omega : V)) (ho : ¬ Even a) :
    ¬ Even (ordinalMul (three : V) a) := by
  have hq := (half_spec ha).1
  have h3q := ordinalMul_mem_omega three_mem_omega hq
  have he : ordinalMul three a = vsucc (ordinalMul two (vsucc (ordinalMul three (half a)))) := by
    calc
      ordinalMul three a = ordinalMul three (vsucc (ordinalMul two (half a))) :=
        congrArg (ordinalMul three) (odd_form ha ho)
      _ = vsucc (vsucc (vsucc (ordinalMul three (ordinalMul two (half a))))) :=
        three_mul_succ (ordinalMul_mem_omega two_mem_omega hq)
      _ = vsucc (vsucc (vsucc (ordinalMul two (ordinalMul three (half a))))) :=
        congrArg (fun x => vsucc (vsucc (vsucc x)))
          (ordinalMul_left_comm_finite three_mem_omega two_mem_omega hq)
      _ = vsucc (ordinalMul two (vsucc (ordinalMul three (half a)))) :=
        (congrArg vsucc (two_mul_succ h3q)).symm
  rw [he]
  exact not_even_succ_two_mul (vsucc_mem_omega h3q)

theorem three_power_mul_not_even {h a : V}
    (hh : h ∈ˢ (omega : V)) (ha : a ∈ˢ (omega : V)) (ho : ¬ Even a) :
    ¬ Even (ordinalMul (ordinalPower (three : V) h) a) := by
  apply natural_induction (fun h => ¬ Even (ordinalMul (ordinalPower (three : V) h) a)) _ _ hh
  · rw [ordinalPower_zero, ordinalMul_one_left (ordinal_natural ha)]
    exact ho
  · intro r hr ih
    rw [finite_power_succ_mul_left three_mem_omega hr ha]
    exact three_mul_not_even (ordinalMul_mem_omega (ordinalPower_mem_omega three_mem_omega hr) ha) ih

def TwoAdicFactorization (x exponent cofactor : V) : Prop :=
  exponent ∈ˢ (omega : V) ∧ Positive cofactor ∧ ¬ Even cofactor ∧
    x = ordinalMul (ordinalPower two exponent) cofactor

theorem positive_twoAdicFactorization_exists {x : V} (hx : Positive x) :
    ∃ exponent cofactor, TwoAdicFactorization x exponent cofactor := by
  classical
  have main : ∀ x : V, IsOrdinal x → Positive x →
      ∃ exponent cofactor, TwoAdicFactorization x exponent cofactor := by
    apply ordinal_induction (fun x => Positive x →
      ∃ exponent cofactor, TwoAdicFactorization x exponent cofactor)
    intro x _ ih hx
    by_cases he : Even x
    · have hq := half_positive_of_even hx he
      obtain ⟨h, a, hh, ha, ho, hfactor⟩ := ih (half x) (even_half_lt hx he) hq
      refine ⟨vsucc h, a, vsucc_mem_omega hh, ha, ho, ?_⟩
      calc
        x = ordinalMul two (half x) := he
        _ = ordinalMul two (ordinalMul (ordinalPower two h) a) :=
          congrArg (ordinalMul two) hfactor
        _ = ordinalMul (ordinalPower two (vsucc h)) a :=
          (finite_power_succ_mul_left two_mem_omega hh ha.1).symm
    · refine ⟨empty, x, empty_mem_omega, hx, he, ?_⟩
      rw [ordinalPower_zero, ordinalMul_one_left (ordinal_natural hx.1)]
  exact main x (ordinal_natural hx.1) hx

noncomputable def twoAdicExponent (x : V) : V := by
  classical
  exact if hx : Positive x then Classical.choose (positive_twoAdicFactorization_exists hx) else empty

noncomputable def twoAdicOddPart (x : V) : V := by
  classical
  exact if hx : Positive x then
    Classical.choose (Classical.choose_spec (positive_twoAdicFactorization_exists hx)) else empty

theorem twoAdicFactorization_spec {x : V} (hx : Positive x) :
    TwoAdicFactorization x (twoAdicExponent x) (twoAdicOddPart x) := by
  simp only [twoAdicExponent, twoAdicOddPart, dite_eq_left hx]
  exact Classical.choose_spec (Classical.choose_spec (positive_twoAdicFactorization_exists hx))

theorem twoAdicExponent_positive_of_even {x : V} (hx : Positive x) (he : Even x) :
    Positive (twoAdicExponent x) := by
  have hs := twoAdicFactorization_spec hx
  refine ⟨hs.1, ?_⟩
  intro hzero
  have hfactor := hs.2.2.2
  rw [hzero, ordinalPower_zero, ordinalMul_one_left (ordinal_natural hs.2.1.1)] at hfactor
  apply hs.2.2.1
  rw [← hfactor]
  exact he

end CollatzOrdinal
