import CollatzPhaseRuns

/-!
# Actual maximal phase and its quadratic setup bound

For a positive odd input, the independently defined factorization of
`n+1` determines the maximal odd run.  Factoring its even endpoint
determines the maximal following even run.  This file proves the complete
guarded execution and, for an input greater than one, the strict endpoint
bound required by the natural-valued typed call rank.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def oddRunLength (n : V) : V := twoAdicExponent (vsucc n)

noncomputable def oddRunCofactor (n : V) : V := twoAdicOddPart (vsucc n)

noncomputable def oddRunEndpoint (n : V) : V := iterate shortcut n (oddRunLength n)

noncomputable def evenRunLength (n : V) : V := twoAdicExponent (oddRunEndpoint n)

noncomputable def maximalPhaseEndpoint (n : V) : V := twoAdicOddPart (oddRunEndpoint n)

noncomputable def maximalPhaseLength (n : V) : V := ordinalAdd (oddRunLength n) (evenRunLength n)

theorem oddRun_factorization {n : V} (hn : Positive n) :
    TwoAdicFactorization (vsucc n) (oddRunLength n) (oddRunCofactor n) :=
  twoAdicFactorization_spec ⟨vsucc_mem_omega hn.1, vsucc_ne_empty n⟩

theorem oddRunLength_positive {n : V} (hn : Positive n) (ho : ¬ Even n) :
    Positive (oddRunLength n) :=
  twoAdicExponent_positive_of_even ⟨vsucc_mem_omega hn.1, vsucc_ne_empty n⟩
    (even_succ_of_not_even hn.1 ho)

theorem oddRun_guarded {n : V} (hn : Positive n) :
    (∀ i, i ∈ˢ oddRunLength n → ¬ Even (iterate shortcut n i)) ∧
      Positive (oddRunEndpoint n) ∧ Even (oddRunEndpoint n) ∧
        vsucc (oddRunEndpoint n) =
          ordinalMul (ordinalPower three (oddRunLength n)) (oddRunCofactor n) := by
  have hs := oddRun_factorization hn
  have hr := odd_prefix_from_factorization hs.1 hn hs.2.1 hs.2.2.2
  exact ⟨hr.1, iterate_positive shortcut (fun _ hp => shortcut_positive hp) hn hs.1,
    odd_run_endpoint_even hs.1 hn hs.2.1 hs.2.2.1 hs.2.2.2, hr.2⟩

theorem evenRun_factorization {n : V} (hn : Positive n) :
    TwoAdicFactorization (oddRunEndpoint n) (evenRunLength n) (maximalPhaseEndpoint n) :=
  twoAdicFactorization_spec (oddRun_guarded hn).2.1

theorem evenRunLength_positive {n : V} (hn : Positive n) :
    Positive (evenRunLength n) :=
  twoAdicExponent_positive_of_even (oddRun_guarded hn).2.1 (oddRun_guarded hn).2.2.1

theorem evenRun_guarded {n : V} (hn : Positive n) :
    (∀ i, i ∈ˢ evenRunLength n → Even (iterate shortcut (oddRunEndpoint n) i)) ∧
      iterate shortcut (oddRunEndpoint n) (evenRunLength n) = maximalPhaseEndpoint n ∧
        ¬ Even (maximalPhaseEndpoint n) := by
  have hs := evenRun_factorization hn
  have hr := even_prefix_from_factorization hs.1 (oddRun_guarded hn).2.1 hs.2.1 hs.2.2.2
  exact ⟨hr.1, hr.2, hs.2.2.1⟩

def MaximalPhaseSpec (n h e y : V) : Prop :=
  Positive h ∧ Positive e ∧ Positive y ∧ ¬ Even y ∧
    (∀ i, i ∈ˢ h → ¬ Even (iterate shortcut n i)) ∧
    (∀ j, j ∈ˢ e → Even (iterate shortcut n (ordinalAdd h j))) ∧
    iterate shortcut n (ordinalAdd h e) = y

theorem maximalPhase_spec {n : V} (hn : Positive n) (ho : ¬ Even n) :
    MaximalPhaseSpec n (oddRunLength n) (evenRunLength n) (maximalPhaseEndpoint n) := by
  have hh := oddRunLength_positive hn ho
  have he := evenRunLength_positive hn
  have hy := (evenRun_factorization hn).2.1
  have hr := evenRun_guarded hn
  refine ⟨hh, he, hy, hr.2.2, (oddRun_guarded hn).1, ?_, ?_⟩
  · intro j hj
    rw [iterate_add shortcut n hh.1 (omega_transitive (evenRunLength n) j he.1 hj)]
    exact hr.1 j hj
  · rw [iterate_add shortcut n hh.1 he.1]
    exact hr.2.1

theorem maximalPhaseLength_positive {n : V} (hn : Positive n) (ho : ¬ Even n) :
    Positive (maximalPhaseLength n) := by
  have hh := oddRunLength_positive hn ho
  have he := evenRunLength_positive hn
  have hin := ordinalAdd_left_subset (ordinal_natural hh.1) (ordinal_natural he.1)
  exact ⟨ordinalAdd_mem_omega hh.1 he.1,
    ne_empty_of_mem (hin empty ((ordinal_natural hh.1).zero_mem_iff.mpr hh.2))⟩

theorem maximalPhase_actual_iterate {n : V} (hn : Positive n) (ho : ¬ Even n) :
    iterate shortcut n (maximalPhaseLength n) = maximalPhaseEndpoint n :=
  (maximalPhase_spec hn ho).2.2.2.2.2.2

theorem maximalPhase_reaches {n : V} (hn : Positive n) (ho : ¬ Even n) :
    Reaches shortcut n (maximalPhaseEndpoint n) :=
  ⟨maximalPhaseLength n, (maximalPhaseLength_positive hn ho).1,
    maximalPhase_actual_iterate hn ho⟩

theorem twoAdicOddPart_le_half_of_even {x : V} (hx : Positive x) (he : Even x) :
    twoAdicOddPart x ⊆ˢ half x := by
  have hs := twoAdicFactorization_spec hx
  have hh := twoAdicExponent_positive_of_even hx he
  obtain ⟨r, hr, her⟩ := natural_is_successor hh.1 hh.2
  have hfactor := hs.2.2.2
  rw [her, finite_power_succ_mul_left two_mem_omega hr hs.2.1.1] at hfactor
  have hp := ordinalPower_mem_omega (two_mem_omega (V := V)) hr
  have hhalf : half x = ordinalMul (ordinalPower two r) (twoAdicOddPart x) := by
    exact (congrArg half hfactor).trans (half_two_mul (ordinalMul_mem_omega hp hs.2.1.1))
  rw [hhalf]
  exact ordinalMul_right_subset (ordinal_natural hp)
    (ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero (ordinal_natural hr))
    (ordinal_natural hs.2.1.1)

theorem maximalPhaseEndpoint_le_first_even {n : V} (hn : Positive n) :
    maximalPhaseEndpoint n ⊆ˢ half (oddRunEndpoint n) :=
  twoAdicOddPart_le_half_of_even (oddRun_guarded hn).2.1 (oddRun_guarded hn).2.2.1

theorem maximalPhase_first_even_identity {n : V} (hn : Positive n) :
    vsucc (ordinalMul two (half (oddRunEndpoint n))) =
      ordinalMul (ordinalPower three (oddRunLength n)) (oddRunCofactor n) := by
  have hg := oddRun_guarded hn
  exact (congrArg vsucc hg.2.2.1).symm.trans hg.2.2.2

theorem maximalPhaseEndpoint_lt_square {n : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one) :
    maximalPhaseEndpoint n ∈ˢ ordinalMul n n := by
  have hs := oddRun_factorization hn
  have hh := oddRunLength_positive hn ho
  have hg := oddRun_guarded hn
  have hy := (evenRun_factorization hn).2.1
  have hhalf := half_positive_of_even hg.2.1 hg.2.2.1
  have hn2 : (two : V) ⊆ˢ n :=
    (ordinal_natural hn.1).succ_subset_iff.mpr (one_mem_of_positive_ne_one hn hne)
  have hfirst := closedPhase_endpoint_from_exact_identity hh hs.2.1 hn.1 hn2 hhalf.1
    hs.2.2.2 (maximalPhase_first_even_identity hn)
  exact ordinal_subset_then_mem (ordinal_natural hy.1) (ordinal_natural hhalf.1)
    (ordinal_natural (ordinalMul_mem_omega hn.1 hn.1))
    (maximalPhaseEndpoint_le_first_even hn) hfirst

noncomputable def oddAboveOneCarrier : V :=
  sep positiveCarrier (fun n : V => ¬ Even n ∧ n ≠ one)

theorem mem_oddAboveOneCarrier {n : V} :
    n ∈ˢ (oddAboveOneCarrier : V) ↔ Positive n ∧ ¬ Even n ∧ n ≠ one := by
  simp only [oddAboveOneCarrier, mem_sep, mem_positiveCarrier]

noncomputable def maximalPhaseGraph : V :=
  boundedGraph oddAboveOneCarrier positiveCarrier maximalPhaseEndpoint

theorem maximalPhaseGraph_isFunctionFrom :
    IsFunctionFrom (maximalPhaseGraph : V) oddAboveOneCarrier positiveCarrier :=
  boundedGraph_isFunctionFrom (fun _ hn => mem_positiveCarrier.mpr
    (evenRun_factorization (mem_oddAboveOneCarrier.mp hn).1).2.1)

theorem maximalPhaseGraph_value {n : V} (hn : n ∈ˢ (oddAboveOneCarrier : V)) :
    value (maximalPhaseGraph : V) n = maximalPhaseEndpoint n :=
  value_boundedGraph hn (mem_positiveCarrier.mpr
    (evenRun_factorization (mem_oddAboveOneCarrier.mp hn).1).2.1)

theorem actualPhase_setup_isBoundedCallDependency {level n : V}
    (hl : level ∈ˢ (omega : V)) (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one) :
    BoundedCallDependency (drainCall (vsucc level) n (maximalPhaseEndpoint n))
      (resolveCall (vsucc level) n) := by
  have hy := (evenRun_factorization hn).2.1
  have hb := maximalPhaseEndpoint_lt_square hn ho hne
  exact Or.inr (Or.inl ⟨vsucc level, n, maximalPhaseEndpoint n,
    ⟨vsucc_mem_omega hl, vsucc_ne_empty level⟩, hn, hy,
    (ordinal_natural (ordinalMul_mem_omega hn.1 hn.1)).subset_of_mem hb, rfl, rfl⟩)

theorem actualPhase_setup_rank_decreases {level n : V}
    (hl : level ∈ˢ (omega : V)) (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one) :
    boundedCallRank (drainCall (vsucc level) n (maximalPhaseEndpoint n)) ∈ˢ
      boundedCallRank (resolveCall (vsucc level) n) :=
  boundedCallDependency_rank_decreases (actualPhase_setup_isBoundedCallDependency hl hn ho hne)

/-- The four-scheme dependency interface with its setup reset fixed to
the actual internal maximal phase.  Source and continuation calls remain
an overapproximation; this is not a concrete selector implementation. -/
def ActualPhaseCallDependency (child parent : V) : Prop :=
  (∃ level current, level ∈ˢ (omega : V) ∧ Positive current ∧
    child = resolveCall level current ∧ parent = resolveCall (vsucc level) current) ∨
  (∃ level anchor, level ∈ˢ (omega : V) ∧ Positive anchor ∧ ¬ Even anchor ∧ anchor ≠ one ∧
    child = drainCall (vsucc level) anchor (maximalPhaseEndpoint anchor) ∧
    parent = resolveCall (vsucc level) anchor) ∨
  (∃ level anchor current, level ∈ˢ (omega : V) ∧ Positive anchor ∧ Positive current ∧
    child = resolveCall level current ∧ parent = drainCall (vsucc level) anchor current) ∨
  (∃ level anchor current next, Positive level ∧ Positive anchor ∧ Positive current ∧ Positive next ∧
    next ∈ˢ current ∧ child = drainCall level anchor next ∧ parent = drainCall level anchor current)

theorem actualPhaseCallDependency_subrelation {child parent : V}
    (h : ActualPhaseCallDependency child parent) : BoundedCallDependency child parent := by
  rcases h with h | ⟨level, anchor, hl, ha, ho, hne, rfl, rfl⟩ | h | h
  · exact Or.inl h
  · exact actualPhase_setup_isBoundedCallDependency hl ha ho hne
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem actualPhaseCallDependency_rank_decreases {child parent : V}
    (h : ActualPhaseCallDependency child parent) :
    boundedCallRank child ∈ˢ boundedCallRank parent :=
  boundedCallDependency_rank_decreases (actualPhaseCallDependency_subrelation h)

theorem actualPhaseCallDependency_wellFounded :
    IsWellFoundedOn (ActualPhaseCallDependency (V := V)) callCarrier := by
  apply internalRanking_wellFounded ordinal_omega boundedCallRankGraph_isFunctionFrom
  intro parent hp child hc hdep
  rw [boundedCallRankGraph_value hc, boundedCallRankGraph_value hp]
  exact actualPhaseCallDependency_rank_decreases hdep

end CollatzOrdinal
