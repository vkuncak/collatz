import CollatzCalibration
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.one
#print axioms CollatzOrdinal.Positive
#print axioms CollatzOrdinal.positiveCarrier
#print axioms CollatzOrdinal.mem_positiveCarrier
#print axioms CollatzOrdinal.positive_one
#print axioms CollatzOrdinal.one_mem_of_positive_ne_one
#print axioms CollatzOrdinal.iterate
#print axioms CollatzOrdinal.iterate_zero
#print axioms CollatzOrdinal.iterate_succ
#print axioms CollatzOrdinal.iterate_positive
#print axioms CollatzOrdinal.iterate_add
#print axioms CollatzOrdinal.iterate_shift
#print axioms CollatzOrdinal.Reaches
#print axioms CollatzOrdinal.reaches_refl
#print axioms CollatzOrdinal.reaches_step
#print axioms CollatzOrdinal.reaches_trans
#print axioms CollatzOrdinal.TerminatesEverywhere
#print axioms CollatzOrdinal.FirstDescent
#print axioms CollatzOrdinal.firstDescent_iff_terminates
#print axioms CollatzOrdinal.StoppedEdge
#print axioms CollatzOrdinal.stoppedGraph
#print axioms CollatzOrdinal.kpair_mem_stoppedGraph
#print axioms CollatzOrdinal.terminates_of_stopped_wellFounded
#print axioms CollatzOrdinal.stopped_wellFounded_of_terminates
#print axioms CollatzOrdinal.stopped_wellFounded_iff_terminates
#print axioms CollatzOrdinal.firstDescent_iff_stopped_wellFounded
#print axioms CollatzOrdinal.basin
#print axioms CollatzOrdinal.mem_basin
#print axioms CollatzOrdinal.FirstHit
#print axioms CollatzOrdinal.firstHit_exists
#print axioms CollatzOrdinal.history
#print axioms CollatzOrdinal.history_isSequence
#print axioms CollatzOrdinal.history_value
#print axioms CollatzOrdinal.terminal_no_stopped_edge
#print axioms CollatzOrdinal.two
#print axioms CollatzOrdinal.three
#print axioms CollatzOrdinal.two_mem_omega
#print axioms CollatzOrdinal.three_mem_omega
#print axioms CollatzOrdinal.two_ne_zero
#print axioms CollatzOrdinal.zero_mem_two
#print axioms CollatzOrdinal.one_mem_two
#print axioms CollatzOrdinal.mem_two_iff
#print axioms CollatzOrdinal.HalfSpec
#print axioms CollatzOrdinal.half_exists
#print axioms CollatzOrdinal.half
#print axioms CollatzOrdinal.half_spec
#print axioms CollatzOrdinal.half_unique
#print axioms CollatzOrdinal.Even
#print axioms CollatzOrdinal.odd_form
#print axioms CollatzOrdinal.ordinary
#print axioms CollatzOrdinal.shortcut
#print axioms CollatzOrdinal.half_positive_of_even
#print axioms CollatzOrdinal.ordinary_positive
#print axioms CollatzOrdinal.shortcut_positive
#print axioms CollatzOrdinal.ordinaryGraph
#print axioms CollatzOrdinal.shortcutGraph
#print axioms CollatzOrdinal.ordinaryGraph_isFunctionFrom
#print axioms CollatzOrdinal.shortcutGraph_isFunctionFrom
#print axioms CollatzOrdinal.ordinary_firstDescent_iff_terminates
#print axioms CollatzOrdinal.shortcut_firstDescent_iff_terminates
#print axioms CollatzOrdinal.ordinary_stopped_wellFounded_iff_terminates
#print axioms CollatzOrdinal.shortcut_stopped_wellFounded_iff_terminates
#print axioms CollatzOrdinal.two_mul_succ
#print axioms CollatzOrdinal.three_mul_succ
#print axioms CollatzOrdinal.half_two_mul
#print axioms CollatzOrdinal.even_two_mul
#print axioms CollatzOrdinal.ordinary_two_mul
#print axioms CollatzOrdinal.shortcut_two_mul
#print axioms CollatzOrdinal.ordinary_eq_shortcut_of_even
#print axioms CollatzOrdinal.odd_ordinary_eq_two_shortcut
#print axioms CollatzOrdinal.odd_ordinary_even
#print axioms CollatzOrdinal.odd_two_steps
#print axioms CollatzOrdinal.odd_ordinary_ne_one
#print axioms CollatzOrdinal.ordinary_reaches_shortcut
#print axioms CollatzOrdinal.reaches_after_first_step
#print axioms CollatzOrdinal.ordinary_reaches_of_shortcut
#print axioms CollatzOrdinal.shortcut_reaches_of_ordinary
#print axioms CollatzOrdinal.ordinary_shortcut_basin_iff
#print axioms CollatzOrdinal.ordinary_shortcut_basin_eq
#print axioms CollatzOrdinal.half_one
#print axioms CollatzOrdinal.one_not_even
#print axioms CollatzOrdinal.half_three
#print axioms CollatzOrdinal.three_not_even
#print axioms CollatzOrdinal.ordinary_three
#print axioms CollatzOrdinal.shortcut_three
#print axioms CollatzOrdinal.ordinary_one
#print axioms CollatzOrdinal.shortcut_one
#print axioms CollatzOrdinal.power_two_positive
#print axioms CollatzOrdinal.power_two_succ
#print axioms CollatzOrdinal.ordinary_power_two_succ
#print axioms CollatzOrdinal.power_two_succ_ne_one
#print axioms CollatzOrdinal.ordinary_power_two_firstHit

#audit_set_representations [
  CollatzOrdinal.firstDescent_iff_terminates,
  CollatzOrdinal.stopped_wellFounded_iff_terminates,
  CollatzOrdinal.firstDescent_iff_stopped_wellFounded,
  CollatzOrdinal.firstHit_exists,
  CollatzOrdinal.history_isSequence,
  CollatzOrdinal.kpair_mem_stoppedGraph,
  CollatzOrdinal.half_unique,
  CollatzOrdinal.ordinaryGraph_isFunctionFrom,
  CollatzOrdinal.shortcutGraph_isFunctionFrom,
  CollatzOrdinal.ordinary_firstDescent_iff_terminates,
  CollatzOrdinal.shortcut_firstDescent_iff_terminates,
  CollatzOrdinal.ordinary_stopped_wellFounded_iff_terminates,
  CollatzOrdinal.shortcut_stopped_wellFounded_iff_terminates,
  CollatzOrdinal.ordinary_shortcut_basin_eq,
  CollatzOrdinal.ordinary_power_two_firstHit
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
