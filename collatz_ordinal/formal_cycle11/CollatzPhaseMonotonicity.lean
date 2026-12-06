import CollatzActualPhase

/-!
# Monotonicity within an actual maximal odd/even phase

The odd prefix increases from its starting value.  Every positive
checkpoint in the following even prefix is at most its first halving.
These are statements about actual internal shortcut iterates.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem odd_shortcut_increases {n : V} (hn : Positive n) (ho : ¬ Even n) :
    n ∈ˢ shortcut n := by
  classical
  have hq := (half_spec hn.1).1
  have h2 := ordinal_natural (ordinalMul_mem_omega two_mem_omega hq)
  have h3 := ordinal_natural (ordinalMul_mem_omega three_mem_omega hq)
  have hmul := ordinalMul_mono_left (ordinal_natural (two_mem_omega (V := V)))
    (ordinal_natural three_mem_omega) (ordinal_natural hq)
    (fun z hz => mem_vsucc.mpr (Or.inl hz))
  have hs : vsucc (ordinalMul two (half n)) ⊆ˢ vsucc (ordinalMul three (half n)) := by
    simpa only [one, ordinalAdd_one] using
      ordinalAdd_mono_left h2 h3 (ordinal_natural (positive_one (V := V)).1) hmul
  have ht := ordinal_subset_then_mem h2.succ h3.succ h3.succ.succ hs
    (self_mem_vsucc (vsucc (ordinalMul three (half n))))
  rw [← odd_form hn.1 ho] at ht
  simpa only [shortcut, ite_eq_right ho] using ht

theorem guarded_odd_prefix_above_start {n h k : V}
    (hn : Positive n) (hh : h ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V))
    (hg : ∀ i, i ∈ˢ h → ¬ Even (iterate shortcut n i)) (hkh : k ⊆ˢ h) :
    n ⊆ˢ iterate shortcut n k := by
  have main : ∀ k, k ∈ˢ (omega : V) → k ⊆ˢ h → n ⊆ˢ iterate shortcut n k := by
    intro k hk
    apply natural_induction (fun k => k ⊆ˢ h → n ⊆ˢ iterate shortcut n k) _ _ hk
    · intro _
      rw [iterate_zero]
      exact fun _ hz => hz
    · intro j hj ih hjh
      have hmem : j ∈ˢ h := hjh j (self_mem_vsucc j)
      have hp := iterate_positive shortcut (fun _ hx => shortcut_positive hx) hn hj
      have hstep := odd_shortcut_increases hp (hg j hmem)
      have hsub := (ordinal_natural (shortcut_positive hp).1).subset_of_mem hstep
      rw [iterate_succ shortcut n hj]
      exact fun z hz => hsub z (ih ((ordinal_natural hh).subset_of_mem hmem) z hz)
  exact main k hk hkh

theorem oddRun_prefix_above_start {n k : V}
    (hn : Positive n) (hk : k ∈ˢ (omega : V)) (hkh : k ⊆ˢ oddRunLength n) :
    n ⊆ˢ iterate shortcut n k :=
  guarded_odd_prefix_above_start hn (oddRun_factorization hn).1 hk
    (oddRun_guarded hn).1 hkh

theorem oddRun_no_target_crossing {n target k : V}
    (hn : Positive n) (_ht : Positive target) (htn : target ⊆ˢ n)
    (hk : k ∈ˢ (omega : V)) (hkh : k ⊆ˢ oddRunLength n) :
    ¬ iterate shortcut n k ∈ˢ target := by
  intro hcross
  have hstart := oddRun_prefix_above_start hn hk hkh
  have hit : iterate shortcut n k ∈ˢ n := htn _ hcross
  exact (ordinal_natural
    (iterate_positive shortcut (fun _ hx => shortcut_positive hx) hn hk).1).not_mem_self
      (hstart _ hit)

theorem guarded_even_prefix_le_first {x e k : V}
    (hx : Positive x) (he : e ∈ˢ (omega : V)) (hk : Positive k)
    (hg : ∀ i, i ∈ˢ e → Even (iterate shortcut x i)) (hke : k ⊆ˢ e) :
    iterate shortcut x k ⊆ˢ half x := by
  classical
  have main : ∀ k, k ∈ˢ (omega : V) → k ≠ empty → k ⊆ˢ e →
      iterate shortcut x k ⊆ˢ half x := by
    intro k hkw
    apply natural_induction
      (fun k => k ≠ empty → k ⊆ˢ e → iterate shortcut x k ⊆ˢ half x) _ _ hkw
    · intro hzero _
      exact False.elim (hzero rfl)
    · intro j hj ih _ hje
      have hmem : j ∈ˢ e := hje j (self_mem_vsucc j)
      by_cases hj0 : j = empty
      · subst j
        have hxEven : Even x := by simpa only [iterate_zero] using hg empty hmem
        rw [iterate_succ shortcut x empty_mem_omega, iterate_zero,
          shortcut, ite_eq_left hxEven]
        exact fun _ hz => hz
      · have hp := iterate_positive shortcut (fun _ hp => shortcut_positive hp) hx hj
        have hev := hg j hmem
        have hlt := even_half_lt hp hev
        have hsub := (ordinal_natural hp.1).subset_of_mem hlt
        rw [iterate_succ shortcut x hj, shortcut, ite_eq_left hev]
        exact fun z hz => ih hj0 ((ordinal_natural he).subset_of_mem hmem) z (hsub z hz)
  exact main k hk.1 hk.2 hke

theorem phase_target_crossing_in_even_run {n target k : V}
    (hn : Positive n) (ht : Positive target) (htn : target ⊆ˢ n)
    (hk : k ∈ˢ vsucc (maximalPhaseLength n))
    (hcross : iterate shortcut n k ∈ˢ target) :
    ∃ j, Positive j ∧ j ⊆ˢ evenRunLength n ∧
      k = ordinalAdd (oddRunLength n) j := by
  have hh := (oddRun_factorization hn).1
  have he := (evenRun_factorization hn).1
  have hsum : k ∈ˢ ordinalAdd (oddRunLength n) (vsucc (evenRunLength n)) := by
    simpa only [maximalPhaseLength, ordinalAdd_succ _ (ordinal_natural he)] using hk
  rcases (mem_ordinalAdd_iff (ordinal_natural hh) (ordinal_natural he).succ).mp hsum with
    hbefore | ⟨j, hj, hkj⟩
  · exact False.elim (oddRun_no_target_crossing hn ht htn
      (omega_transitive _ _ hh hbefore) ((ordinal_natural hh).subset_of_mem hbefore) hcross)
  · have hjw := omega_transitive _ _ (vsucc_mem_omega he) hj
    have hje : j ⊆ˢ evenRunLength n := by
      rcases mem_vsucc.mp hj with hlt | rfl
      · exact (ordinal_natural he).subset_of_mem hlt
      · exact fun _ hz => hz
    have hj0 : j ≠ empty := by
      intro hz
      rw [hz, ordinalAdd_zero] at hkj
      subst k
      exact oddRun_no_target_crossing hn ht htn hh (fun _ hz => hz) hcross
    exact ⟨j, ⟨hjw, hj0⟩, hje, hkj⟩

theorem phase_target_crossing_le_first_even {n target k : V}
    (hn : Positive n) (ht : Positive target) (htn : target ⊆ˢ n)
    (hk : k ∈ˢ vsucc (maximalPhaseLength n))
    (hcross : iterate shortcut n k ∈ˢ target) :
    iterate shortcut n k ⊆ˢ half (oddRunEndpoint n) := by
  obtain ⟨j, hj, hje, rfl⟩ := phase_target_crossing_in_even_run hn ht htn hk hcross
  have hh := (oddRun_factorization hn).1
  rw [iterate_add shortcut n hh hj.1]
  exact guarded_even_prefix_le_first (oddRun_guarded hn).2.1
    (evenRun_factorization hn).1 hj (evenRun_guarded hn).1 hje

theorem guarded_even_endpoint_le_prefix {x e k : V}
    (hx : Positive x) (he : e ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V))
    (hg : ∀ i, i ∈ˢ e → Even (iterate shortcut x i)) (hke : k ⊆ˢ e) :
    iterate shortcut x e ⊆ˢ iterate shortcut x k := by
  classical
  have main : ∀ e, e ∈ˢ (omega : V) →
      (∀ i, i ∈ˢ e → Even (iterate shortcut x i)) →
      ∀ k, k ∈ˢ (omega : V) → k ⊆ˢ e →
        iterate shortcut x e ⊆ˢ iterate shortcut x k := by
    intro e he
    apply natural_induction (fun e =>
      (∀ i, i ∈ˢ e → Even (iterate shortcut x i)) →
      ∀ k, k ∈ˢ (omega : V) → k ⊆ˢ e →
        iterate shortcut x e ⊆ˢ iterate shortcut x k) _ _ he
    · intro _ k _ hk0
      have hz : k = empty := by
        apply ext
        intro z
        exact ⟨hk0 z, fun h => False.elim (not_mem_empty z h)⟩
      rw [hz]
      exact fun _ hz => hz
    · intro r hr ih hguard k hkw hkr
      rcases ((ordinal_natural hkw).subset_iff (ordinal_natural hr).succ).mp hkr with
        rfl | hmem
      · exact fun _ hz => hz
      · have hkle : k ⊆ˢ r := by
          rcases mem_vsucc.mp hmem with hlt | rfl
          · exact (ordinal_natural hr).subset_of_mem hlt
          · exact fun _ hz => hz
        have hprev := ih (fun i hi => hguard i (mem_vsucc.mpr (Or.inl hi))) k hkw hkle
        have hp := iterate_positive shortcut (fun _ hp => shortcut_positive hp) hx hr
        have hev := hguard r (self_mem_vsucc r)
        have hstep := (ordinal_natural hp.1).subset_of_mem (even_half_lt hp hev)
        rw [iterate_succ shortcut x hr, shortcut, ite_eq_left hev]
        exact fun z hz => hprev z (hstep z hz)
  exact main e he hg k hk hke

theorem maximalPhaseEndpoint_le_crossing {n target k : V}
    (hn : Positive n) (ht : Positive target) (htn : target ⊆ˢ n)
    (hk : k ∈ˢ vsucc (maximalPhaseLength n))
    (hcross : iterate shortcut n k ∈ˢ target) :
    maximalPhaseEndpoint n ⊆ˢ iterate shortcut n k := by
  obtain ⟨j, hj, hje, rfl⟩ := phase_target_crossing_in_even_run hn ht htn hk hcross
  rw [iterate_add shortcut n (oddRun_factorization hn).1 hj.1]
  have h := guarded_even_endpoint_le_prefix (oddRun_guarded hn).2.1
    (evenRun_factorization hn).1 hj.1 (evenRun_guarded hn).1 hje
  rw [(evenRun_guarded hn).2.1] at h
  exact h

theorem maximalPhase_no_earlier_one {n k : V}
    (hn : Positive n) (hne : n ≠ one) (hk : k ∈ˢ maximalPhaseLength n) :
    iterate shortcut n k ≠ one := by
  have hh := (oddRun_factorization hn).1
  have he := (evenRun_factorization hn).1
  change k ∈ˢ ordinalAdd (oddRunLength n) (evenRunLength n) at hk
  rcases (mem_ordinalAdd_iff (ordinal_natural hh) (ordinal_natural he)).mp hk with
    hodd | ⟨j, hj, rfl⟩
  · have hstart := oddRun_prefix_above_start hn (omega_transitive _ _ hh hodd)
      ((ordinal_natural hh).subset_of_mem hodd)
    intro hone
    rw [hone] at hstart
    exact (ordinal_natural (positive_one (V := V)).1).not_mem_self
      (hstart one (one_mem_of_positive_ne_one hn hne))
  · have hjw := omega_transitive _ _ he hj
    rw [iterate_add shortcut n hh hjw]
    intro hone
    change iterate shortcut (oddRunEndpoint n) j = one at hone
    have hEven := (evenRun_guarded hn).1 j hj
    rw [hone] at hEven
    exact one_not_even hEven

end CollatzOrdinal
