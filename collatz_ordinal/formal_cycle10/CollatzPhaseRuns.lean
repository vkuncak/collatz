import CollatzTwoAdicFactors

/-!
# Exact guarded odd and even runs in the internal shortcut dynamics

The factorizations in the hypotheses are arithmetic descriptions of a
positive input.  The conclusions derive actual iterate identities and
every intermediate parity guard; no orbit identity is assumed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem iterate_succ_start (H : V → V) (n : V) {k : V}
    (hk : k ∈ˢ (omega : V)) :
    iterate H n (vsucc k) = iterate H (H n) k :=
  (iterate_succ H n hk).trans (iterate_shift H n hk).symm

theorem shortcut_succ_of_double_succ {n b : V}
    (hn : Positive n) (hb : b ∈ˢ (omega : V))
    (he : vsucc n = ordinalMul two b) :
    ¬ Even n ∧ vsucc (shortcut n) = ordinalMul three b := by
  classical
  have hsucc : Even (vsucc n) := he.symm ▸ even_two_mul hb
  have ho := (even_succ_iff_not_even hn.1).mp hsucc
  have hq := (half_spec hn.1).1
  have hdouble : ordinalMul two (vsucc (half n)) = ordinalMul two b :=
    (two_mul_succ hq).trans ((congrArg vsucc (odd_form hn.1 ho)).symm.trans he)
  have hfactor := ordinalMul_left_cancel_finite two_mem_omega two_ne_zero
    (vsucc_mem_omega hq) hb hdouble
  refine ⟨ho, ?_⟩
  rw [shortcut, ite_eq_right ho, ← three_mul_succ hq, hfactor]

theorem odd_prefix_from_factorization {h n a : V}
    (hh : h ∈ˢ (omega : V)) (hn : Positive n) (ha : Positive a)
    (hinput : vsucc n = ordinalMul (ordinalPower two h) a) :
    (∀ i, i ∈ˢ h → ¬ Even (iterate shortcut n i)) ∧
      vsucc (iterate shortcut n h) = ordinalMul (ordinalPower three h) a := by
  have main : ∀ h, h ∈ˢ (omega : V) → ∀ n a,
      Positive n → Positive a → vsucc n = ordinalMul (ordinalPower two h) a →
      (∀ i, i ∈ˢ h → ¬ Even (iterate shortcut n i)) ∧
        vsucc (iterate shortcut n h) = ordinalMul (ordinalPower three h) a := by
    intro h hh
    apply natural_induction (fun h => ∀ n a,
      Positive n → Positive a → vsucc n = ordinalMul (ordinalPower two h) a →
      (∀ i, i ∈ˢ h → ¬ Even (iterate shortcut n i)) ∧
        vsucc (iterate shortcut n h) = ordinalMul (ordinalPower three h) a) _ _ hh
    · intro n a _ ha he
      refine ⟨fun i hi => False.elim (not_mem_empty i hi), ?_⟩
      simpa only [iterate_zero, ordinalPower_zero,
        ordinalMul_one_left (ordinal_natural ha.1)] using he
    · intro r hr ih n a hn ha he
      have hp2 := ordinalPower_mem_omega (two_mem_omega (V := V)) hr
      have hp3 := ordinalPower_mem_omega (three_mem_omega (V := V)) hr
      have hb := ordinalMul_mem_omega hp2 ha.1
      rw [finite_power_succ_mul_left two_mem_omega hr ha.1] at he
      obtain ⟨ho, hs⟩ := shortcut_succ_of_double_succ hn hb he
      have h3a : Positive (ordinalMul three a) :=
        ⟨ordinalMul_mem_omega three_mem_omega ha.1,
          ordinalMul_ne_zero (ordinal_natural three_mem_omega)
            (ne_empty_of_mem (self_mem_vsucc two)) (ordinal_natural ha.1) ha.2⟩
      have hnext : vsucc (shortcut n) = ordinalMul (ordinalPower two r) (ordinalMul three a) :=
        hs.trans (ordinalMul_left_comm_finite three_mem_omega hp2 ha.1)
      have hrun := ih (shortcut n) (ordinalMul three a) (shortcut_positive hn) h3a hnext
      constructor
      · intro i hi
        by_cases hi0 : i = empty
        · simpa only [hi0, iterate_zero] using ho
        · have hiw := omega_transitive (vsucc r) i (vsucc_mem_omega hr) hi
          obtain ⟨j, hj, rfl⟩ := natural_is_successor hiw hi0
          rw [iterate_succ_start shortcut n hj]
          exact hrun.1 j (ordinal_successor_lt_cancel (ordinal_natural hr) hi)
      · rw [iterate_succ_start shortcut n hr, hrun.2,
          ordinalPower_succ three (ordinal_natural hr),
          ← ordinalMul_assoc (ordinal_natural hp3) (ordinal_natural three_mem_omega)
            (ordinal_natural ha.1)]
  exact main h hh n a hn ha hinput

theorem odd_run_endpoint_even {h n a : V}
    (hh : h ∈ˢ (omega : V)) (hn : Positive n) (ha : Positive a)
    (ho : ¬ Even a) (hinput : vsucc n = ordinalMul (ordinalPower two h) a) :
    Even (iterate shortcut n h) := by
  have hr := odd_prefix_from_factorization hh hn ha hinput
  have hp := iterate_positive shortcut (fun _ hp => shortcut_positive hp) hn hh
  apply even_of_not_even_succ hp.1
  rw [hr.2]
  exact three_power_mul_not_even hh ha.1 ho

theorem even_prefix_from_factorization {e x b : V}
    (he : e ∈ˢ (omega : V)) (hx : Positive x) (hb : Positive b)
    (hinput : x = ordinalMul (ordinalPower two e) b) :
    (∀ i, i ∈ˢ e → Even (iterate shortcut x i)) ∧
      iterate shortcut x e = b := by
  have main : ∀ e, e ∈ˢ (omega : V) → ∀ x b,
      Positive x → Positive b → x = ordinalMul (ordinalPower two e) b →
      (∀ i, i ∈ˢ e → Even (iterate shortcut x i)) ∧
        iterate shortcut x e = b := by
    intro e he
    apply natural_induction (fun e => ∀ x b,
      Positive x → Positive b → x = ordinalMul (ordinalPower two e) b →
      (∀ i, i ∈ˢ e → Even (iterate shortcut x i)) ∧
        iterate shortcut x e = b) _ _ he
    · intro x b _ hb hinput
      refine ⟨fun i hi => False.elim (not_mem_empty i hi), ?_⟩
      simpa only [iterate_zero, ordinalPower_zero,
        ordinalMul_one_left (ordinal_natural hb.1)] using hinput
    · intro r hr ih x b hx hb hinput
      have hp := ordinalPower_mem_omega (two_mem_omega (V := V)) hr
      have hq := ordinalMul_mem_omega hp hb.1
      rw [finite_power_succ_mul_left two_mem_omega hr hb.1] at hinput
      have hxEven : Even x := hinput.symm ▸ even_two_mul hq
      have hnext : shortcut x = ordinalMul (ordinalPower two r) b := by
        rw [hinput, shortcut_two_mul hq]
      have hrun := ih (shortcut x) b (shortcut_positive hx) hb hnext
      constructor
      · intro i hi
        by_cases hi0 : i = empty
        · simpa only [hi0, iterate_zero] using hxEven
        · have hiw := omega_transitive (vsucc r) i (vsucc_mem_omega hr) hi
          obtain ⟨j, hj, rfl⟩ := natural_is_successor hiw hi0
          rw [iterate_succ_start shortcut x hj]
          exact hrun.1 j (ordinal_successor_lt_cancel (ordinal_natural hr) hi)
      · rw [iterate_succ_start shortcut x hr]
        exact hrun.2
  exact main e he x b hx hb hinput

theorem twoAdicFactorization_unique {x e a f b : V}
    (hx : Positive x) (ha : TwoAdicFactorization x e a)
    (hb : TwoAdicFactorization x f b) : e = f ∧ a = b := by
  have hra := even_prefix_from_factorization ha.1 hx ha.2.1 ha.2.2.2
  have hrb := even_prefix_from_factorization hb.1 hx hb.2.1 hb.2.2.2
  have hef : e = f := by
    rcases (ordinal_natural ha.1).trichotomy (ordinal_natural hb.1) with h | h | h
    · exact False.elim (ha.2.2.1 (hra.2 ▸ hrb.1 e h))
    · exact h
    · exact False.elim (hb.2.2.1 (hrb.2 ▸ hra.1 f h))
  refine ⟨hef, ?_⟩
  rw [hef] at hra
  exact hra.2.symm.trans hrb.2

theorem maximal_even_run {x : V} (hx : Positive x) :
    (∀ i, i ∈ˢ twoAdicExponent x → Even (iterate shortcut x i)) ∧
      iterate shortcut x (twoAdicExponent x) = twoAdicOddPart x ∧
        ¬ Even (iterate shortcut x (twoAdicExponent x)) := by
  have hs := twoAdicFactorization_spec hx
  have hr := even_prefix_from_factorization hs.1 hx hs.2.1 hs.2.2.2
  exact ⟨hr.1, hr.2, hr.2.symm ▸ hs.2.2.1⟩

end CollatzOrdinal
