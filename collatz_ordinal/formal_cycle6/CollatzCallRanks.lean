import CollatzCheckpoints
import Jech.Chapter02.GeometricOrders
import Jech.Chapter02.ArithmeticExercises

/-!
# Internal ordinal ranks for hierarchy call dependencies

Resolve(level,n) has rank omega*(2*level+1)+n.
Drain(level,anchor,current) has rank omega*(2*level)+current.
The anchor is retained in the invocation code, but does not affect rank.
These ranks order calls and recursive continuations, not return events.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def callRankTarget : V := ordinalMul omega omega

theorem callRankTarget_ordinal : IsOrdinal (callRankTarget : V) :=
  ordinal_mul ordinal_omega ordinal_omega

theorem callRankTarget_eq_omega_squared :
    (callRankTarget : V) = ordinalPower omega two := by
  simpa only [callRankTarget, two, one] using (ordinalPower_two (ordinal_omega (V := V))).symm

noncomputable def omegaBlockRank (stage current : V) : V :=
  ordinalAdd (ordinalMul omega stage) current

theorem omegaBlockRank_below_next {stage current : V}
    (hs : stage ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) :
    omegaBlockRank stage current ∈ˢ ordinalMul omega (vsucc stage) := by
  unfold omegaBlockRank
  rw [ordinalMul_succ _ (ordinal_natural hs)]
  exact ordinalAdd_strictMono (ordinal_mul ordinal_omega (ordinal_natural hs)) ordinal_omega hc

theorem omegaBlockRank_mem_target {stage current : V}
    (hs : stage ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) :
    omegaBlockRank stage current ∈ˢ (callRankTarget : V) := by
  have hnext : ordinalMul omega (vsucc stage) ∈ˢ (callRankTarget : V) :=
    ordinalMul_strictMono ordinal_omega (ne_empty_of_mem (empty_mem_omega (V := V)))
      ordinal_omega (vsucc_mem_omega hs)
  exact callRankTarget_ordinal.transitive _ _ hnext (omegaBlockRank_below_next hs hc)

theorem omegaBlockRank_stage_lt {a b x y : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hx : x ∈ˢ (omega : V)) (hy : y ∈ˢ (omega : V)) (hab : a ∈ˢ b) :
    omegaBlockRank a x ∈ˢ omegaBlockRank b y := by
  have hstage := ordinalMul_mono_right ordinal_omega (ordinal_natural (vsucc_mem_omega ha))
    (ordinal_natural hb) ((ordinal_natural hb).succ_subset_iff.mpr hab)
  have htail := ordinalAdd_left_subset (ordinal_mul ordinal_omega (ordinal_natural hb))
    (ordinal_natural hy)
  exact htail _ (hstage _ (omegaBlockRank_below_next ha hx))

theorem omegaBlockRank_current_lt {stage x y : V}
    (hs : stage ∈ˢ (omega : V)) (hy : y ∈ˢ (omega : V)) (hxy : x ∈ˢ y) :
    omegaBlockRank stage x ∈ˢ omegaBlockRank stage y :=
  ordinalAdd_strictMono (ordinal_mul ordinal_omega (ordinal_natural hs)) (ordinal_natural hy) hxy

noncomputable def resolveCallRank (level current : V) : V :=
  omegaBlockRank (vsucc (ordinalMul two level)) current

noncomputable def drainCallRank (level current : V) : V :=
  omegaBlockRank (ordinalMul two level) current

theorem resolveCallRank_mem_target {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) :
    resolveCallRank level current ∈ˢ (callRankTarget : V) :=
  omegaBlockRank_mem_target (vsucc_mem_omega (ordinalMul_mem_omega two_mem_omega hl)) hc

theorem drainCallRank_mem_target {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) :
    drainCallRank level current ∈ˢ (callRankTarget : V) :=
  omegaBlockRank_mem_target (ordinalMul_mem_omega two_mem_omega hl) hc

/-- Inheritance calls the same input at the predecessor hierarchy level. -/
theorem inherit_call_rank_decreases {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) :
    resolveCallRank level current ∈ˢ resolveCallRank (vsucc level) current := by
  apply omegaBlockRank_stage_lt
    (vsucc_mem_omega (ordinalMul_mem_omega two_mem_omega hl))
    (vsucc_mem_omega (ordinalMul_mem_omega two_mem_omega (vsucc_mem_omega hl))) hc hc
  rw [two_mul_succ hl]
  exact mem_vsucc.mpr (Or.inl (self_mem_vsucc (vsucc (ordinalMul two level))))

/-- The initial phase may reset the current value to any finite positive
value.  The lower stage coefficient proves decrease independently. -/
theorem setup_call_rank_decreases {level anchor current : V}
    (hl : level ∈ˢ (omega : V)) (ha : anchor ∈ˢ (omega : V))
    (hc : current ∈ˢ (omega : V)) :
    drainCallRank level current ∈ˢ resolveCallRank level anchor :=
  omegaBlockRank_stage_lt (ordinalMul_mem_omega two_mem_omega hl)
    (vsucc_mem_omega (ordinalMul_mem_omega two_mem_omega hl)) hc ha
    (self_mem_vsucc (ordinalMul two level))

/-- A drain at level+1 calls the supplied selector at level. -/
theorem source_call_rank_decreases {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) :
    resolveCallRank level current ∈ˢ drainCallRank (vsucc level) current := by
  apply omegaBlockRank_stage_lt
    (vsucc_mem_omega (ordinalMul_mem_omega two_mem_omega hl))
    (ordinalMul_mem_omega two_mem_omega (vsucc_mem_omega hl)) hc hc
  rw [two_mul_succ hl]
  exact self_mem_vsucc (vsucc (ordinalMul two level))

/-- Only the current natural decreases on a same-level continuation. -/
theorem continuation_call_rank_decreases {level current next : V}
    (hl : level ∈ˢ (omega : V)) (hc : current ∈ˢ (omega : V)) (hnext : next ∈ˢ current) :
    drainCallRank level next ∈ˢ drainCallRank level current :=
  omegaBlockRank_current_lt (ordinalMul_mem_omega two_mem_omega hl) hc hnext

end CollatzOrdinal

#print axioms CollatzOrdinal.callRankTarget_eq_omega_squared
#print axioms CollatzOrdinal.setup_call_rank_decreases
#print axioms CollatzOrdinal.source_call_rank_decreases
