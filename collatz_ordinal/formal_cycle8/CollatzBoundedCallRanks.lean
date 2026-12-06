import CollatzCallHeight

/-!
# Natural ranks when setup resets are bounded by the squared input

This is a new relation, not a change to Cycle 6 CallDependency.  Only
setup edges are restricted: 0<y<=N*N.  All other typed schemes remain.
R(0,n) has rank zero; R(r+1,n) has rank n^(2^(r+1))+2*r+1;
D(r+1,N,y) has rank y^(2^r)+2*r.  Every value is in internal omega.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem finite_power_strict_base {a b p : V}
    (ha : Positive a) (hb : b ∈ˢ (omega : V)) (hp : Positive p) (hab : a ∈ˢ b) :
    ordinalPower a p ∈ˢ ordinalPower b p := by
  obtain ⟨r, hr, rfl⟩ := natural_is_successor hp.1 hp.2
  have hmono := ordinalPower_mono_base (ordinal_natural ha.1) (ordinal_natural hb)
    (ordinal_natural hr) ((ordinal_natural hb).subset_of_mem hab)
  have hlt := ordinalMul_strictMono
    (ordinal_power (ordinal_natural ha.1) (ordinal_natural hr))
    (ordinalPower_ne_zero (ordinal_natural ha.1) ha.2 (ordinal_natural hr))
    (ordinal_natural hb) hab
  have hle := ordinalMul_mono_left
    (ordinal_power (ordinal_natural ha.1) (ordinal_natural hr))
    (ordinal_power (ordinal_natural hb) (ordinal_natural hr)) (ordinal_natural hb) hmono
  rw [ordinalPower_succ a (ordinal_natural hr), ordinalPower_succ b (ordinal_natural hr)]
  exact hle _ hlt

theorem square_power_two_level {n level : V}
    (hn : n ∈ˢ (omega : V)) (hl : level ∈ˢ (omega : V)) :
    ordinalPower (ordinalMul n n) (ordinalPower two level) =
      ordinalPower n (ordinalPower two (vsucc level)) := by
  have hp := ordinalPower_mem_omega two_mem_omega hl
  rw [← ordinalPower_two (ordinal_natural hn)]
  change ordinalPower (ordinalPower n two) (ordinalPower two level) =
    ordinalPower n (ordinalPower two (vsucc level))
  rw [ordinalPower_power (ordinal_natural hn) (ordinal_natural two_mem_omega) (ordinal_natural hp),
    ordinalPower_succ two (ordinal_natural hl), ordinalMul_comm_finite hp two_mem_omega]

noncomputable def boundedResolveRank (level current : V) : V := by
  classical
  exact if level = empty then empty else
    vsucc (ordinalAdd (ordinalPower current (ordinalPower two level))
      (ordinalMul two (sUnion level)))

noncomputable def boundedDrainRank (level current : V) : V :=
  ordinalAdd (ordinalPower current (ordinalPower two (sUnion level)))
    (ordinalMul two (sUnion level))

theorem boundedResolveRank_zero (current : V) : boundedResolveRank empty current = empty := by
  unfold boundedResolveRank
  rw [ite_eq_left rfl]

theorem boundedResolveRank_successor {level : V} (hl : level ∈ˢ (omega : V)) (current : V) :
    boundedResolveRank (vsucc level) current =
      vsucc (ordinalAdd (ordinalPower current (ordinalPower two (vsucc level)))
        (ordinalMul two level)) := by
  unfold boundedResolveRank
  rw [ite_eq_right (vsucc_ne_empty level), (ordinal_natural hl).union_succ]

theorem boundedDrainRank_successor {level : V} (hl : level ∈ˢ (omega : V)) (current : V) :
    boundedDrainRank (vsucc level) current =
      ordinalAdd (ordinalPower current (ordinalPower two level)) (ordinalMul two level) := by
  unfold boundedDrainRank
  rw [(ordinal_natural hl).union_succ]

theorem boundedDrainRank_one {current : V} (hc : current ∈ˢ (omega : V)) :
    boundedDrainRank one current = current := by
  rw [one, boundedDrainRank_successor empty_mem_omega, ordinalPower_zero,
    ordinalMul_zero, ordinalAdd_zero, ordinalPower_one (ordinal_natural hc)]

theorem boundedResolveRank_mem_omega {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) :
    boundedResolveRank level current ∈ˢ (omega : V) := by
  by_cases hl0 : level = empty
  · rw [hl0, boundedResolveRank_zero]
    exact empty_mem_omega
  · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl hl0
    rw [boundedResolveRank_successor hr]
    exact vsucc_mem_omega (ordinalAdd_mem_omega
      (ordinalPower_mem_omega hc (ordinalPower_mem_omega two_mem_omega (vsucc_mem_omega hr)))
      (ordinalMul_mem_omega two_mem_omega hr))

theorem boundedDrainRank_mem_omega {level current : V}
    (hl : Positive level) (hc : current ∈ˢ (omega : V)) :
    boundedDrainRank level current ∈ˢ (omega : V) := by
  obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
  rw [boundedDrainRank_successor hr]
  exact ordinalAdd_mem_omega
    (ordinalPower_mem_omega hc (ordinalPower_mem_omega two_mem_omega hr))
    (ordinalMul_mem_omega two_mem_omega hr)

theorem bounded_source_successor {level : V} (hl : Positive level) (current : V) :
    boundedDrainRank (vsucc level) current = vsucc (boundedResolveRank level current) := by
  obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
  rw [boundedDrainRank_successor (vsucc_mem_omega hr), boundedResolveRank_successor hr,
    two_mul_succ hr,
    ordinalAdd_succ _ (ordinal_natural (vsucc_mem_omega (ordinalMul_mem_omega two_mem_omega hr))),
    ordinalAdd_succ _ (ordinal_natural (ordinalMul_mem_omega two_mem_omega hr))]

theorem bounded_setup_max_successor {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) :
    boundedResolveRank (vsucc level) current =
      vsucc (boundedDrainRank (vsucc level) (ordinalMul current current)) := by
  rw [boundedResolveRank_successor hl, boundedDrainRank_successor hl,
    square_power_two_level hc hl]

theorem bounded_source_rank_decreases {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : Positive current) :
    boundedResolveRank level current ∈ˢ boundedDrainRank (vsucc level) current := by
  by_cases hl0 : level = empty
  · rw [hl0, boundedResolveRank_zero]
    change (empty : V) ∈ˢ boundedDrainRank one current
    rw [boundedDrainRank_one hc.1]
    exact (ordinal_natural hc.1).zero_mem_iff.mpr hc.2
  · rw [bounded_source_successor ⟨hl, hl0⟩]
    exact self_mem_vsucc _

theorem bounded_setup_rank_decreases {level anchor current : V}
    (hl : level ∈ˢ (omega : V)) (ha : Positive anchor) (hc : Positive current)
    (hbound : current ⊆ˢ ordinalMul anchor anchor) :
    boundedDrainRank (vsucc level) current ∈ˢ boundedResolveRank (vsucc level) anchor := by
  have hp := ordinalPower_mem_omega two_mem_omega hl
  have hNN := ordinalMul_mem_omega ha.1 ha.1
  have hmono := ordinalPower_mono_base (ordinal_natural hc.1) (ordinal_natural hNN)
    (ordinal_natural hp) hbound
  have hsum := ordinalAdd_mono_left
    (ordinal_natural (ordinalPower_mem_omega hc.1 hp))
    (ordinal_natural (ordinalPower_mem_omega hNN hp))
    (ordinal_natural (ordinalMul_mem_omega two_mem_omega hl)) hmono
  rw [bounded_setup_max_successor hl ha.1]
  have hcRank := boundedDrainRank_mem_omega ⟨vsucc_mem_omega hl, vsucc_ne_empty level⟩ hc.1
  have hmRank := boundedDrainRank_mem_omega ⟨vsucc_mem_omega hl, vsucc_ne_empty level⟩ hNN
  apply ordinal_subset_then_mem (ordinal_natural hcRank) (ordinal_natural hmRank)
    (ordinal_natural hmRank).succ _ (self_mem_vsucc _)
  simpa only [boundedDrainRank_successor hl] using hsum

theorem bounded_continuation_rank_decreases {level current next : V}
    (hl : Positive level) (hc : Positive current) (hn : Positive next) (hlt : next ∈ˢ current) :
    boundedDrainRank level next ∈ˢ boundedDrainRank level current := by
  obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
  have hp := ordinalPower_mem_omega two_mem_omega hr
  have hp0 := ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero (ordinal_natural hr)
  have hpow := finite_power_strict_base hn hc.1 ⟨hp, hp0⟩ hlt
  rw [boundedDrainRank_successor hr, boundedDrainRank_successor hr]
  exact ordinalAdd_strictMono_left_finite (ordinalPower_mem_omega hn.1 hp)
    (ordinalPower_mem_omega hc.1 hp) (ordinalMul_mem_omega two_mem_omega hr) hpow

theorem bounded_inherit_rank_decreases {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : Positive current) :
    boundedResolveRank level current ∈ˢ boundedResolveRank (vsucc level) current := by
  have hsmall := bounded_source_rank_decreases hl hc
  have hlarge := bounded_setup_rank_decreases hl hc hc
    (ordinalMul_right_subset (ordinal_natural hc.1) hc.2 (ordinal_natural hc.1))
  exact (ordinal_natural (boundedResolveRank_mem_omega (vsucc_mem_omega hl) hc.1)).transitive
    _ _ hlarge hsmall

def BoundedCallDependency (child parent : V) : Prop :=
  (∃ level current, level ∈ˢ (omega : V) ∧ Positive current ∧
    child = resolveCall level current ∧ parent = resolveCall (vsucc level) current) ∨
  (∃ level anchor current, Positive level ∧ Positive anchor ∧ Positive current ∧
    current ⊆ˢ ordinalMul anchor anchor ∧
    child = drainCall level anchor current ∧ parent = resolveCall level anchor) ∨
  (∃ level anchor current, level ∈ˢ (omega : V) ∧ Positive anchor ∧ Positive current ∧
    child = resolveCall level current ∧ parent = drainCall (vsucc level) anchor current) ∨
  (∃ level anchor current next, Positive level ∧ Positive anchor ∧ Positive current ∧ Positive next ∧
    next ∈ˢ current ∧ child = drainCall level anchor next ∧ parent = drainCall level anchor current)

theorem boundedCallDependency_subrelation {child parent : V}
    (h : BoundedCallDependency child parent) : CallDependency child parent := by
  rcases h with h | ⟨level, anchor, current, hl, ha, hc, _, hec, hep⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨level, anchor, current, hl, ha, hc, hec, hep⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

noncomputable def boundedCallRank (state : V) : V := by
  classical
  exact if pairFirst state = empty then
    boundedDrainRank (pairFirst (pairSecond state))
      (pairSecond (pairSecond (pairSecond state)))
  else boundedResolveRank (pairFirst (pairSecond state))
      (pairSecond (pairSecond (pairSecond state)))

theorem boundedCallRank_resolve (level current : V) :
    boundedCallRank (resolveCall level current) = boundedResolveRank level current := by
  classical
  unfold boundedCallRank resolveCall
  simp only [pairFirst_kpair, pairSecond_kpair, ite_eq_right (positive_one (V := V)).2]

theorem boundedCallRank_drain (level anchor current : V) :
    boundedCallRank (drainCall level anchor current) = boundedDrainRank level current := by
  classical
  unfold boundedCallRank drainCall
  rw [pairFirst_kpair, ite_eq_left rfl]
  simp only [pairFirst_kpair, pairSecond_kpair]

theorem boundedCallRank_mem_omega {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    boundedCallRank state ∈ˢ (omega : V) := by
  rcases mem_callCarrier.mp hs with
    ⟨level, current, hl, hc, rfl⟩ | ⟨level, anchor, current, hl, _, hc, rfl⟩
  · rw [boundedCallRank_resolve]
    exact boundedResolveRank_mem_omega hl hc.1
  · rw [boundedCallRank_drain]
    exact boundedDrainRank_mem_omega hl hc.1

theorem boundedCallDependency_rank_decreases {child parent : V}
    (h : BoundedCallDependency child parent) : boundedCallRank child ∈ˢ boundedCallRank parent := by
  rcases h with
    ⟨level, current, hl, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, hl, ha, hc, hbound, rfl, rfl⟩ |
    ⟨level, anchor, current, hl, _, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, next, hl, _, hc, hn, hlt, rfl, rfl⟩
  · rw [boundedCallRank_resolve, boundedCallRank_resolve]
    exact bounded_inherit_rank_decreases hl hc
  · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
    rw [boundedCallRank_drain, boundedCallRank_resolve]
    exact bounded_setup_rank_decreases hr ha hc hbound
  · rw [boundedCallRank_resolve, boundedCallRank_drain]
    exact bounded_source_rank_decreases hl hc
  · rw [boundedCallRank_drain, boundedCallRank_drain]
    exact bounded_continuation_rank_decreases hl hc hn hlt

noncomputable def boundedCallRankGraph : V :=
  boundedGraph callCarrier omega boundedCallRank

theorem boundedCallRankGraph_isFunctionFrom :
    IsFunctionFrom (boundedCallRankGraph : V) callCarrier omega :=
  boundedGraph_isFunctionFrom (fun _ hs => boundedCallRank_mem_omega hs)

theorem boundedCallRankGraph_value {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    value (boundedCallRankGraph : V) state = boundedCallRank state :=
  value_boundedGraph hs (boundedCallRank_mem_omega hs)

theorem boundedCallDependency_wellFounded :
    IsWellFoundedOn (BoundedCallDependency (V := V)) callCarrier := by
  apply internalRanking_wellFounded ordinal_omega boundedCallRankGraph_isFunctionFrom
  intro parent hp child hc hdep
  rw [boundedCallRankGraph_value hc, boundedCallRankGraph_value hp]
  exact boundedCallDependency_rank_decreases hdep

end CollatzOrdinal
