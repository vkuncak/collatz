import CollatzCheckpoints
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.firstHit_unique
#print axioms CollatzOrdinal.firstHit_one
#print axioms CollatzOrdinal.one_mem_basin
#print axioms CollatzOrdinal.basin_next
#print axioms CollatzOrdinal.firstHit_prepend
#print axioms CollatzOrdinal.leastTime
#print axioms CollatzOrdinal.leastTime_spec
#print axioms CollatzOrdinal.leastTime_eq_of_firstHit
#print axioms CollatzOrdinal.leastTime_mem_omega
#print axioms CollatzOrdinal.leastTime_one
#print axioms CollatzOrdinal.leastTime_successor
#print axioms CollatzOrdinal.leastTime_edge_decreases
#print axioms CollatzOrdinal.basin_wellFounded
#print axioms CollatzOrdinal.hittingTimeGraph
#print axioms CollatzOrdinal.hittingTimeGraph_isFunctionFrom
#print axioms CollatzOrdinal.hittingTimeGraph_value
#print axioms CollatzOrdinal.basin_initialSegment_one
#print axioms CollatzOrdinal.basin_initialSegment_next
#print axioms CollatzOrdinal.rankImage_empty
#print axioms CollatzOrdinal.rankImage_singleton
#print axioms CollatzOrdinal.hittingTimeGraph_isRankFunction
#print axioms CollatzOrdinal.basin_rank_eq_hittingTimeGraph
#print axioms CollatzOrdinal.basin_rank_value
#print axioms CollatzOrdinal.basin_height_subset_omega
#print axioms CollatzOrdinal.power_two_mem_ordinary_basin
#print axioms CollatzOrdinal.ordinary_leastTime_power_two
#print axioms CollatzOrdinal.ordinary_hittingTimeGraph_range
#print axioms CollatzOrdinal.ordinary_basin_height
#print axioms CollatzOrdinal.ordinary_basin_rank_power_two
#print axioms CollatzOrdinal.ordinaryBasinRank
#print axioms CollatzOrdinal.ordinaryBasinHeight
#print axioms CollatzOrdinal.ordinaryBasinHeight_eq_omega
#print axioms CollatzOrdinal.ordinaryBasinRank_eq_hittingTimeGraph
#print axioms CollatzOrdinal.ordinaryBasinRank_one
#print axioms CollatzOrdinal.ordinaryBasinRank_successor
#print axioms CollatzOrdinal.ordinaryBasinRank_power_two
#print axioms CollatzOrdinal.Advances
#print axioms CollatzOrdinal.advances_reaches
#print axioms CollatzOrdinal.internalRanking_wellFounded
#print axioms CollatzOrdinal.checkpoints_terminate
#print axioms CollatzOrdinal.checkpoint_transfer
#print axioms CollatzOrdinal.checkpoint_transfer_from_ordinal

#audit_set_representations [
  CollatzOrdinal.firstHit_unique,
  CollatzOrdinal.leastTime_successor,
  CollatzOrdinal.leastTime_edge_decreases,
  CollatzOrdinal.basin_wellFounded,
  CollatzOrdinal.hittingTimeGraph_isFunctionFrom,
  CollatzOrdinal.hittingTimeGraph_isRankFunction,
  CollatzOrdinal.basin_rank_eq_hittingTimeGraph,
  CollatzOrdinal.basin_height_subset_omega,
  CollatzOrdinal.ordinary_hittingTimeGraph_range,
  CollatzOrdinal.ordinaryBasinHeight_eq_omega,
  CollatzOrdinal.ordinaryBasinRank_eq_hittingTimeGraph,
  CollatzOrdinal.ordinaryBasinRank_successor,
  CollatzOrdinal.ordinaryBasinRank_power_two,
  CollatzOrdinal.internalRanking_wellFounded,
  CollatzOrdinal.checkpoints_terminate,
  CollatzOrdinal.checkpoint_transfer,
  CollatzOrdinal.checkpoint_transfer_from_ordinal
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
