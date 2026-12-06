import CollatzParityEvaluator

/-!
# Internal parity stability under an even increment

Every arithmetic parameter belongs to the internal omega.  The proofs use
the already checked internal half operation and finite ordinal arithmetic.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem finite_add_right_cancel {a b c : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V))
    (he : ordinalAdd a c = ordinalAdd b c) : a = b := by
  rw [ordinalAdd_comm_finite ha hc, ordinalAdd_comm_finite hb hc] at he
  exact ordinalAdd_left_cancel (ordinal_natural hc) (ordinal_natural ha)
    (ordinal_natural hb) he

theorem half_add_two_mul {m t : V}
    (hm : m ∈ˢ (omega : V)) (ht : t ∈ˢ (omega : V)) :
    half (ordinalAdd m (ordinalMul two t)) = ordinalAdd (half m) t := by
  have hq := (half_spec hm).1
  have h2t := ordinalMul_mem_omega two_mem_omega ht
  apply half_unique (ordinalAdd_mem_omega hm h2t)
  refine ⟨ordinalAdd_mem_omega hq ht, ?_⟩
  rcases (half_spec hm).2 with heven | hodd
  · left
    calc
      ordinalAdd m (ordinalMul two t) =
          ordinalAdd (ordinalMul two (half m)) (ordinalMul two t) :=
        congrArg (fun x => ordinalAdd x (ordinalMul two t)) heven
      _ = ordinalMul two (ordinalAdd (half m) t) :=
        (ordinalMul_add (ordinal_natural two_mem_omega)
          (ordinal_natural hq) (ordinal_natural ht)).symm
  · right
    calc
      ordinalAdd m (ordinalMul two t) =
          ordinalAdd (vsucc (ordinalMul two (half m))) (ordinalMul two t) :=
        congrArg (fun x => ordinalAdd x (ordinalMul two t)) hodd
      _ = vsucc (ordinalAdd (ordinalMul two (half m)) (ordinalMul two t)) :=
        ordinalAdd_succ_left_finite _ h2t
      _ = vsucc (ordinalMul two (ordinalAdd (half m) t)) :=
        congrArg vsucc (ordinalMul_add (ordinal_natural two_mem_omega)
          (ordinal_natural hq) (ordinal_natural ht)).symm

theorem even_add_two_mul_iff {m t : V}
    (hm : m ∈ˢ (omega : V)) (ht : t ∈ˢ (omega : V)) :
    Even (ordinalAdd m (ordinalMul two t)) ↔ Even m := by
  have hq := (half_spec hm).1
  have h2q := ordinalMul_mem_omega two_mem_omega hq
  have h2t := ordinalMul_mem_omega two_mem_omega ht
  unfold Even
  rw [half_add_two_mul hm ht, ordinalMul_add (ordinal_natural two_mem_omega)
    (ordinal_natural hq) (ordinal_natural ht)]
  exact ⟨fun h => finite_add_right_cancel hm h2q h2t h,
    fun h => congrArg (fun x => ordinalAdd x (ordinalMul two t)) h⟩

theorem shortcut_add_two_mul_even {m t : V}
    (hm : m ∈ˢ (omega : V)) (ht : t ∈ˢ (omega : V)) (heven : Even m) :
    shortcut (ordinalAdd m (ordinalMul two t)) = ordinalAdd (shortcut m) t := by
  classical
  have hlift := (even_add_two_mul_iff hm ht).mpr heven
  rw [shortcut, ite_eq_left hlift, shortcut, ite_eq_left heven, half_add_two_mul hm ht]

theorem shortcut_add_two_mul_odd {m t : V}
    (hm : m ∈ˢ (omega : V)) (ht : t ∈ˢ (omega : V)) (hodd : ¬ Even m) :
    shortcut (ordinalAdd m (ordinalMul two t)) =
      ordinalAdd (shortcut m) (ordinalMul three t) := by
  classical
  have hlift : ¬ Even (ordinalAdd m (ordinalMul two t)) :=
    fun h => hodd ((even_add_two_mul_iff hm ht).mp h)
  have hq := (half_spec hm).1
  have h3t := ordinalMul_mem_omega three_mem_omega ht
  rw [shortcut, ite_eq_right hlift, shortcut, ite_eq_right hodd,
    half_add_two_mul hm ht, ordinalMul_add (ordinal_natural three_mem_omega)
      (ordinal_natural hq) (ordinal_natural ht),
    ordinalAdd_succ_left_finite _ h3t, ordinalAdd_succ_left_finite _ h3t]

/-- A dyadic successor increment is visibly even, without internal
subtraction or a modular-arithmetic representation. -/
theorem dyadic_succ_increment {d t : V}
    (hd : d ∈ˢ (omega : V)) (ht : t ∈ˢ (omega : V)) :
    ordinalMul (ordinalPower two (vsucc d)) t =
      ordinalMul two (ordinalMul (ordinalPower two d) t) := by
  have hD := ordinalPower_mem_omega two_mem_omega hd
  rw [ordinalPower_succ _ (ordinal_natural hd),
    ordinalMul_comm_finite hD two_mem_omega,
    ← ordinalMul_assoc (ordinal_natural two_mem_omega)
      (ordinal_natural hD) (ordinal_natural ht)]

theorem even_add_dyadic_succ_iff {m d t : V}
    (hm : m ∈ˢ (omega : V)) (hd : d ∈ˢ (omega : V)) (ht : t ∈ˢ (omega : V)) :
    Even (ordinalAdd m (ordinalMul (ordinalPower two (vsucc d)) t)) ↔ Even m := by
  rw [dyadic_succ_increment hd ht]
  exact even_add_two_mul_iff hm
    (ordinalMul_mem_omega (ordinalPower_mem_omega two_mem_omega hd) ht)

/-- One actual shortcut step consumes one power of two from a dyadic
increment.  The new finite multiplier is t or 3*t according to parity. -/
theorem shortcut_dyadic_lift_step {m d t : V}
    (hm : m ∈ˢ (omega : V)) (hd : d ∈ˢ (omega : V)) (ht : t ∈ˢ (omega : V)) :
    ∃ u, u ∈ˢ (omega : V) ∧
      shortcut (ordinalAdd m (ordinalMul (ordinalPower two (vsucc d)) t)) =
        ordinalAdd (shortcut m) (ordinalMul (ordinalPower two d) u) := by
  classical
  have hD := ordinalPower_mem_omega two_mem_omega hd
  have hDt := ordinalMul_mem_omega hD ht
  rw [dyadic_succ_increment hd ht]
  by_cases heven : Even m
  · exact ⟨t, ht, shortcut_add_two_mul_even hm hDt heven⟩
  · refine ⟨ordinalMul three t, ordinalMul_mem_omega three_mem_omega ht, ?_⟩
    rw [shortcut_add_two_mul_odd hm hDt heven,
      ordinalMul_left_comm_finite three_mem_omega hD ht]

end CollatzOrdinal

#print axioms CollatzOrdinal.even_add_two_mul_iff
#print axioms CollatzOrdinal.shortcut_dyadic_lift_step
