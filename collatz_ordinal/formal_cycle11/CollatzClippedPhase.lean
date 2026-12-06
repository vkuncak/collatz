import CollatzPhaseMonotonicity

/-!
# Least original-target crossing within an actual maximal phase

The target is retained separately from the phase input.  A positive
target at most the input is crossed first at the least eligible internal
time, when such a crossing exists.  Otherwise the full phase is retained.
All maximal-run guards are kept independently of this shortened endpoint.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def phaseCrossingTimes (n target : V) : V :=
  sep (vsucc (maximalPhaseLength n))
    (fun k => k ≠ empty ∧ iterate shortcut n k ∈ˢ target)

theorem mem_phaseCrossingTimes {n target k : V} :
    k ∈ˢ phaseCrossingTimes n target ↔
      k ∈ˢ vsucc (maximalPhaseLength n) ∧ k ≠ empty ∧ iterate shortcut n k ∈ˢ target :=
  mem_sep

theorem phaseCrossingTimes_least_exists {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : ∃ k, k ∈ˢ phaseCrossingTimes n target) :
    ∃ k, IsLeastIn (fun a b : V => a ∈ˢ b) (phaseCrossingTimes n target) k := by
  apply ordinal_omega.wellOrder.least (phaseCrossingTimes n target)
  · intro k hk
    exact omega_transitive _ _ (vsucc_mem_omega (maximalPhaseLength_positive hn ho).1)
      (mem_phaseCrossingTimes.mp hk).1
  · exact hne

noncomputable def clippedPhaseLength (n target : V) : V := by
  classical
  exact if h : ∃ k, IsLeastIn (fun a b : V => a ∈ˢ b) (phaseCrossingTimes n target) k
    then Classical.choose h else maximalPhaseLength n

noncomputable def clippedPhaseEndpoint (n target : V) : V :=
  iterate shortcut n (clippedPhaseLength n target)

theorem clippedPhaseLength_least {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : ∃ k, k ∈ˢ phaseCrossingTimes n target) :
    IsLeastIn (fun a b : V => a ∈ˢ b) (phaseCrossingTimes n target)
      (clippedPhaseLength n target) := by
  have he := phaseCrossingTimes_least_exists hn ho hne
  simp only [clippedPhaseLength, dite_eq_left he]
  exact Classical.choose_spec he

theorem clippedPhaseLength_eq_full_of_no_crossing {n target : V}
    (hne : ¬ ∃ k, k ∈ˢ phaseCrossingTimes n target) :
    clippedPhaseLength n target = maximalPhaseLength n := by
  have hnot : ¬ ∃ k, IsLeastIn (fun a b : V => a ∈ˢ b) (phaseCrossingTimes n target) k := by
    rintro ⟨k, hk, _⟩
    exact hne ⟨k, hk⟩
  simp only [clippedPhaseLength, dite_eq_right hnot]

theorem clippedPhaseLength_bounds {n target : V}
    (hn : Positive n) (ho : ¬ Even n) :
    Positive (clippedPhaseLength n target) ∧
      clippedPhaseLength n target ∈ˢ vsucc (maximalPhaseLength n) := by
  classical
  by_cases he : ∃ k, k ∈ˢ phaseCrossingTimes n target
  · have hs := mem_phaseCrossingTimes.mp (clippedPhaseLength_least hn ho he).1
    exact ⟨⟨omega_transitive _ _ (vsucc_mem_omega (maximalPhaseLength_positive hn ho).1)
      hs.1, hs.2.1⟩, hs.1⟩
  · rw [clippedPhaseLength_eq_full_of_no_crossing he]
    exact ⟨maximalPhaseLength_positive hn ho, self_mem_vsucc _⟩

theorem clippedPhaseEndpoint_positive {n target : V}
    (hn : Positive n) (ho : ¬ Even n) : Positive (clippedPhaseEndpoint n target) :=
  iterate_positive shortcut (fun _ hp => shortcut_positive hp) hn
    (clippedPhaseLength_bounds (target := target) hn ho).1.1

theorem clippedPhase_advance {n target : V}
    (hn : Positive n) (ho : ¬ Even n) : Advances shortcut n (clippedPhaseEndpoint n target) :=
  ⟨clippedPhaseLength n target, (clippedPhaseLength_bounds hn ho).1.1,
    (clippedPhaseLength_bounds hn ho).1.2, rfl⟩

theorem clippedPhase_hits_of_crossing {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : ∃ k, k ∈ˢ phaseCrossingTimes n target) :
    clippedPhaseEndpoint n target ∈ˢ target :=
  (mem_phaseCrossingTimes.mp (clippedPhaseLength_least hn ho hne).1).2.2

theorem clippedPhase_no_earlier_crossing {n target j : V}
    (hn : Positive n) (ho : ¬ Even n) (htn : target ⊆ˢ n)
    (hj : j ∈ˢ clippedPhaseLength n target) : ¬ iterate shortcut n j ∈ˢ target := by
  classical
  intro hcross
  have hk := clippedPhaseLength_bounds (target := target) hn ho
  have hjw := omega_transitive _ _ hk.1.1 hj
  have hj0 : j ≠ empty := by
    intro hz
    rw [hz, iterate_zero] at hcross
    exact (ordinal_natural hn.1).not_mem_self (htn _ hcross)
  have hjfull := (ordinal_natural (vsucc_mem_omega (maximalPhaseLength_positive hn ho).1)).transitive
    _ _ hk.2 hj
  have hjX := mem_phaseCrossingTimes.mpr ⟨hjfull, hj0, hcross⟩
  have hleast := clippedPhaseLength_least hn ho ⟨j, hjX⟩
  rcases hleast.2 j hjX with he | hrev
  · exact (ordinal_natural hjw).not_mem_self (he ▸ hj)
  · exact (ordinal_natural hk.1.1).mem_asymm hj hrev

theorem clippedPhase_even_run_position {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (ht : Positive target) (htn : target ⊆ˢ n) :
    ∃ j, Positive j ∧ j ⊆ˢ evenRunLength n ∧
      clippedPhaseLength n target = ordinalAdd (oddRunLength n) j := by
  classical
  by_cases he : ∃ k, k ∈ˢ phaseCrossingTimes n target
  · exact phase_target_crossing_in_even_run hn ht htn
      (clippedPhaseLength_bounds hn ho).2 (clippedPhase_hits_of_crossing hn ho he)
  · rw [clippedPhaseLength_eq_full_of_no_crossing he]
    exact ⟨evenRunLength n, evenRunLength_positive hn, fun _ hz => hz, rfl⟩

theorem clippedPhaseEndpoint_le_first_even {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (ht : Positive target) (htn : target ⊆ˢ n) :
    clippedPhaseEndpoint n target ⊆ˢ half (oddRunEndpoint n) := by
  obtain ⟨j, hj, hje, htime⟩ := clippedPhase_even_run_position hn ho ht htn
  unfold clippedPhaseEndpoint
  rw [htime, iterate_add shortcut n (oddRun_factorization hn).1 hj.1]
  exact guarded_even_prefix_le_first (oddRun_guarded hn).2.1
    (evenRun_factorization hn).1 hj (evenRun_guarded hn).1 hje

theorem maximalPhaseEndpoint_le_clipped {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (ht : Positive target) (htn : target ⊆ˢ n) :
    maximalPhaseEndpoint n ⊆ˢ clippedPhaseEndpoint n target := by
  obtain ⟨j, hj, hje, htime⟩ := clippedPhase_even_run_position hn ho ht htn
  unfold clippedPhaseEndpoint
  rw [htime, iterate_add shortcut n (oddRun_factorization hn).1 hj.1]
  have h := guarded_even_endpoint_le_prefix (oddRun_guarded hn).2.1
    (evenRun_factorization hn).1 hj.1 (evenRun_guarded hn).1 hje
  rw [(evenRun_guarded hn).2.1] at h
  exact h

theorem clippedPhase_success_iff_full_phase {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (ht : Positive target) (htn : target ⊆ˢ n) :
    clippedPhaseEndpoint n target ∈ˢ target ↔ maximalPhaseEndpoint n ∈ˢ target := by
  constructor
  · intro hcross
    exact ordinal_subset_then_mem (ordinal_natural (evenRun_factorization hn).2.1.1)
      (ordinal_natural (clippedPhaseEndpoint_positive hn ho).1) (ordinal_natural ht.1)
      (maximalPhaseEndpoint_le_clipped hn ho ht htn) hcross
  · intro hfull
    apply clippedPhase_hits_of_crossing hn ho
    refine ⟨maximalPhaseLength n, mem_phaseCrossingTimes.mpr
      ⟨self_mem_vsucc _, (maximalPhaseLength_positive hn ho).2, ?_⟩⟩
    rw [maximalPhase_actual_iterate hn ho]
    exact hfull

theorem maximalPhase_first_even_lt_square {n : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one) :
    half (oddRunEndpoint n) ∈ˢ ordinalMul n n := by
  have hs := oddRun_factorization hn
  have hh := oddRunLength_positive hn ho
  have hg := oddRun_guarded hn
  have hhalf := half_positive_of_even hg.2.1 hg.2.2.1
  have hn2 : (two : V) ⊆ˢ n :=
    (ordinal_natural hn.1).succ_subset_iff.mpr (one_mem_of_positive_ne_one hn hne)
  exact closedPhase_endpoint_from_exact_identity hh hs.2.1 hn.1 hn2 hhalf.1
    hs.2.2.2 (maximalPhase_first_even_identity hn)

theorem clippedPhaseEndpoint_lt_square {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one)
    (ht : Positive target) (htn : target ⊆ˢ n) :
    clippedPhaseEndpoint n target ∈ˢ ordinalMul n n :=
  ordinal_subset_then_mem (ordinal_natural (clippedPhaseEndpoint_positive hn ho).1)
    (ordinal_natural (half_spec (oddRun_guarded hn).2.1.1).1)
    (ordinal_natural (ordinalMul_mem_omega hn.1 hn.1))
    (clippedPhaseEndpoint_le_first_even hn ho ht htn)
    (maximalPhase_first_even_lt_square hn ho hne)

theorem clippedPhase_full_guards_retained {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (ht : Positive target) (htn : target ⊆ˢ n) :
    MaximalPhaseSpec n (oddRunLength n) (evenRunLength n) (maximalPhaseEndpoint n) ∧
      ∃ j, Positive j ∧ j ⊆ˢ evenRunLength n ∧
        clippedPhaseLength n target = ordinalAdd (oddRunLength n) j :=
  ⟨maximalPhase_spec hn ho, clippedPhase_even_run_position hn ho ht htn⟩

theorem clippedPhase_no_earlier_one {n target k : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one)
    (hk : k ∈ˢ clippedPhaseLength n target) : iterate shortcut n k ≠ one := by
  have hfull := (clippedPhaseLength_bounds (target := target) hn ho).2
  have hlt : k ∈ˢ maximalPhaseLength n := by
    rcases mem_vsucc.mp hfull with hbefore | heq
    · exact (ordinal_natural (maximalPhaseLength_positive hn ho).1).transitive _ _ hbefore hk
    · exact heq ▸ hk
  exact maximalPhase_no_earlier_one hn hne hlt

noncomputable def clippedPhaseGraph : V :=
  boundedGraph oddAboveOneCarrier positiveCarrier (fun n => clippedPhaseEndpoint n n)

theorem clippedPhaseGraph_isFunctionFrom :
    IsFunctionFrom (clippedPhaseGraph : V) oddAboveOneCarrier positiveCarrier := by
  apply boundedGraph_isFunctionFrom
  intro n hn
  have hs := mem_oddAboveOneCarrier.mp hn
  exact mem_positiveCarrier.mpr (clippedPhaseEndpoint_positive hs.1 hs.2.1)

theorem clippedPhaseGraph_value {n : V} (hn : n ∈ˢ (oddAboveOneCarrier : V)) :
    value (clippedPhaseGraph : V) n = clippedPhaseEndpoint n n := by
  have hs := mem_oddAboveOneCarrier.mp hn
  exact value_boundedGraph hn
    (mem_positiveCarrier.mpr (clippedPhaseEndpoint_positive hs.1 hs.2.1))

theorem clippedPhase_setup_isBoundedCallDependency {level n : V}
    (hl : level ∈ˢ (omega : V)) (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one) :
    BoundedCallDependency (drainCall (vsucc level) n (clippedPhaseEndpoint n n))
      (resolveCall (vsucc level) n) := by
  have hy := clippedPhaseEndpoint_positive (target := n) hn ho
  have hb := clippedPhaseEndpoint_lt_square hn ho hne hn (fun _ hz => hz)
  exact Or.inr (Or.inl ⟨vsucc level, n, clippedPhaseEndpoint n n,
    ⟨vsucc_mem_omega hl, vsucc_ne_empty level⟩, hn, hy,
    (ordinal_natural (ordinalMul_mem_omega hn.1 hn.1)).subset_of_mem hb, rfl, rfl⟩)

theorem clippedPhase_setup_rank_decreases {level n : V}
    (hl : level ∈ˢ (omega : V)) (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one) :
    boundedCallRank (drainCall (vsucc level) n (clippedPhaseEndpoint n n)) ∈ˢ
      boundedCallRank (resolveCall (vsucc level) n) :=
  boundedCallDependency_rank_decreases (clippedPhase_setup_isBoundedCallDependency hl hn ho hne)

def ClippedPhaseCallDependency (child parent : V) : Prop :=
  (∃ level current, level ∈ˢ (omega : V) ∧ Positive current ∧
    child = resolveCall level current ∧ parent = resolveCall (vsucc level) current) ∨
  (∃ level anchor, level ∈ˢ (omega : V) ∧ Positive anchor ∧ ¬ Even anchor ∧ anchor ≠ one ∧
    child = drainCall (vsucc level) anchor (clippedPhaseEndpoint anchor anchor) ∧
    parent = resolveCall (vsucc level) anchor) ∨
  (∃ level anchor current, level ∈ˢ (omega : V) ∧ Positive anchor ∧ Positive current ∧
    child = resolveCall level current ∧ parent = drainCall (vsucc level) anchor current) ∨
  (∃ level anchor current next, Positive level ∧ Positive anchor ∧ Positive current ∧ Positive next ∧
    next ∈ˢ current ∧ child = drainCall level anchor next ∧ parent = drainCall level anchor current)

theorem clippedPhaseCallDependency_subrelation {child parent : V}
    (h : ClippedPhaseCallDependency child parent) : BoundedCallDependency child parent := by
  rcases h with h | ⟨level, anchor, hl, ha, ho, hne, rfl, rfl⟩ | h | h
  · exact Or.inl h
  · exact clippedPhase_setup_isBoundedCallDependency hl ha ho hne
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem clippedPhaseCallDependency_rank_decreases {child parent : V}
    (h : ClippedPhaseCallDependency child parent) :
    boundedCallRank child ∈ˢ boundedCallRank parent :=
  boundedCallDependency_rank_decreases (clippedPhaseCallDependency_subrelation h)

theorem clippedPhaseCallDependency_wellFounded :
    IsWellFoundedOn (ClippedPhaseCallDependency (V := V)) callCarrier := by
  apply internalRanking_wellFounded ordinal_omega boundedCallRankGraph_isFunctionFrom
  intro parent hp child hc hdep
  rw [boundedCallRankGraph_value hc, boundedCallRankGraph_value hp]
  exact clippedPhaseCallDependency_rank_decreases hdep

end CollatzOrdinal
