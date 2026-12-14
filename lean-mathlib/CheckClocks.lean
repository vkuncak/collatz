import CollatzAnalysis.SimpleResidue
import CollatzAnalysis.PeakLoss
import CollatzAnalysis.Accurate
import CollatzAnalysis.ScoreRanges
import CollatzAnalysis.AllBands
import CollatzAnalysis.Active
import CollatzAnalysis.VolumeTail
import CollatzAnalysis.VolumeLimit
import CollatzAnalysis.HeightSample
import CollatzAnalysis.ProfileAverage
import CollatzAnalysis.ProfileExcess

#print axioms CollatzAnalysis.Clock.reciprocal_sum
#print axioms CollatzAnalysis.Clock.log_bound
#print axioms CollatzAnalysis.Clock.simple_log
#print axioms CollatzAnalysis.Clock.half_log_two
#print axioms CollatzAnalysis.Clock.product_upper
#print axioms CollatzAnalysis.Clock.distinct_to_one
#print axioms CollatzAnalysis.Clock.weak_residue
#print axioms CollatzAnalysis.Clock.repeat_before
#print axioms CollatzAnalysis.Clock.one_dip
#print axioms CollatzAnalysis.Clock.window_log
#print axioms CollatzAnalysis.Clock.time_loss
#print axioms CollatzAnalysis.Clock.zero_iff
#print axioms CollatzAnalysis.Clock.weight_pos
#print axioms CollatzAnalysis.Clock.weight_log
#print axioms CollatzAnalysis.Clock.optimal
#print axioms CollatzAnalysis.Clock.cost_bounds
#print axioms CollatzAnalysis.Clock.gain_bounds
#print axioms CollatzAnalysis.Clock.gain_uniform
#print axioms CollatzAnalysis.Clock.deviation_bounds
#print axioms CollatzAnalysis.Clock.residue_uniform
#print axioms CollatzAnalysis.Clock.terminal_prediction
#print axioms CollatzAnalysis.Comparison.at_71
#print axioms CollatzAnalysis.Comparison.block_71
#print axioms CollatzAnalysis.Comparison.growing
#print axioms CollatzAnalysis.Comparison.rhin_gap
#print axioms CollatzAnalysis.Comparison.rhin
#print axioms CollatzAnalysis.Comparison.determinant
#print axioms CollatzAnalysis.Comparison.lam_log
#print axioms CollatzAnalysis.Comparison.before_close
#print axioms CollatzAnalysis.Comparison.arbitrarily_good
#print axioms CollatzAnalysis.Comparison.square_root
#print axioms CollatzAnalysis.Comparison.score_of_farey
#print axioms CollatzAnalysis.Comparison.long_counter
#print axioms CollatzAnalysis.Comparison.long_block
#print axioms CollatzAnalysis.Comparison.short_cert
#print axioms CollatzAnalysis.Comparison.short_counter
#print axioms CollatzAnalysis.Comparison.short_gap
#print axioms CollatzAnalysis.Comparison.at_64
#print axioms CollatzAnalysis.Comparison.short_block
#print axioms CollatzAnalysis.Comparison.at_record
#print axioms CollatzAnalysis.Comparison.all_starts
#print axioms CollatzAnalysis.Comparison.medium_gap
#print axioms CollatzAnalysis.Comparison.at_19
#print axioms CollatzAnalysis.Comparison.middle_exits
#print axioms CollatzAnalysis.Comparison.shorter
#print axioms CollatzAnalysis.Comparison.all_records
#print axioms CollatzAnalysis.Comparison.all_blocks
#print axioms CollatzAnalysis.Comparison.table_free
#print axioms CollatzAnalysis.Comparison.initial_gap
#print axioms CollatzAnalysis.Comparison.log_accuracy
#print axioms CollatzAnalysis.Comparison.above_start
#print axioms CollatzAnalysis.Comparison.active_iff
#print axioms CollatzAnalysis.Comparison.changed_iff
#print axioms CollatzAnalysis.Comparison.list_iff
#print axioms CollatzAnalysis.Comparison.change_index
#print axioms CollatzAnalysis.Comparison.list_sufficient
#print axioms CollatzAnalysis.Comparison.list_recurrent
#print axioms CollatzAnalysis.Visits.prefix_growth
#print axioms CollatzAnalysis.Visits.width_estimate
#print axioms CollatzAnalysis.Visits.tail_estimate
#print axioms CollatzAnalysis.Visits.tail
#print axioms CollatzAnalysis.Visits.Sample.round
#print axioms CollatzAnalysis.Visits.Sample.fixed_error
#print axioms CollatzAnalysis.Visits.Sample.fixed
#print axioms CollatzAnalysis.Visits.Sample.step_bound
#print axioms CollatzAnalysis.Visits.Sample.increasing
#print axioms CollatzAnalysis.Visits.Sample.coeff_bound
#print axioms CollatzAnalysis.Visits.Sample.bounded
#print axioms CollatzAnalysis.Visits.Sample.coeff_le
#print axioms CollatzAnalysis.Visits.Sample.limit_le
#print axioms CollatzAnalysis.Visits.Sample.deadline_error
#print axioms CollatzAnalysis.Visits.Sample.converges
#print axioms CollatzAnalysis.Visits.Sample.coeff_tendsto
#print axioms CollatzAnalysis.Visits.volume_limit
#print axioms CollatzAnalysis.Visits.clipped_blocks
#print axioms CollatzAnalysis.Visits.height_limit
#print axioms CollatzAnalysis.Visits.one_le_U
#print axioms CollatzAnalysis.Visits.U_mod
#print axioms CollatzAnalysis.Visits.U_step
#print axioms CollatzAnalysis.Visits.sum_period
#print axioms CollatzAnalysis.Visits.sum_triple
#print axioms CollatzAnalysis.Visits.sum_third
#print axioms CollatzAnalysis.Visits.average_even
#print axioms CollatzAnalysis.Visits.average_odd
#print axioms CollatzAnalysis.Visits.average_add
#print axioms CollatzAnalysis.Visits.average_scale
#print axioms CollatzAnalysis.Visits.average_const
#print axioms CollatzAnalysis.Visits.average_le
#print axioms CollatzAnalysis.Visits.as_average
#print axioms CollatzAnalysis.Visits.mean
#print axioms CollatzAnalysis.Visits.clipped_mean
#print axioms CollatzAnalysis.Visits.half_more
#print axioms CollatzAnalysis.Visits.U_le_next
#print axioms CollatzAnalysis.Visits.average_repeat
#print axioms CollatzAnalysis.Visits.average_increasing
#print axioms CollatzAnalysis.Visits.excess_base
#print axioms CollatzAnalysis.Visits.excess_nonneg
#print axioms CollatzAnalysis.Visits.excess_coeff
#print axioms CollatzAnalysis.Visits.excess_step
#print axioms CollatzAnalysis.Visits.excess_bound
#print axioms CollatzAnalysis.Visits.excess_mono
#print axioms CollatzAnalysis.Visits.excess_limit
#print axioms CollatzAnalysis.Visits.E_bounds
#print axioms CollatzAnalysis.Visits.E_step
#print axioms CollatzAnalysis.Visits.height_difference
#print axioms CollatzAnalysis.Visits.constant_bound
