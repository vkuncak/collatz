import Collatz.BandRecord
import Collatz.TwoLandings
import Collatz.HighArc
import Collatz.ArcCount
import Collatz.ArcBudget
import Collatz.TimeEnvelope
import Collatz.FiniteRank
import Collatz.TerminalClock
import Collatz.LastTwoTicks
import Collatz.TerminalOrder
import Collatz.ClockExamples

#print axioms Collatz.WordGrowth.band_spec
#print axioms Collatz.WordGrowth.maximum
#print axioms Collatz.FallClock.before
#print axioms Collatz.FallClock.tick
#print axioms Collatz.FallClock.sample
#print axioms Collatz.FallClock.time_succ
#print axioms Collatz.FallClock.at_most
#print axioms Collatz.FallClock.readAt_eq
#print axioms Collatz.FallClock.example239
#print axioms Collatz.FallClock.maximum_iff_time
#print axioms Collatz.FallClock.time_eq
#print axioms Collatz.FallClock.last_iff
#print axioms Collatz.FallClock.at_peak
#print axioms Collatz.FallClock.to_peak
#print axioms Collatz.FallClock.latest_spec
#print axioms Collatz.FallClock.peak_spec
#print axioms Collatz.FallClock.latest_iff
#print axioms Collatz.FallClock.target_iff_latest
#print axioms Collatz.FallClock.excursion_iff_peaks
#print axioms Collatz.FallClock.five_bits
#print axioms Collatz.FallClock.delayed
#print axioms Collatz.FallClock.two_times
#print axioms Collatz.FallClock.winning_budget
#print axioms Collatz.FallClock.rectangle
#print axioms Collatz.FallClock.record_column
#print axioms Collatz.FallClock.latest_column
#print axioms Collatz.FallClock.two_columns
#print axioms Collatz.FallClock.nine_bits
#print axioms Collatz.BandRecord.outside
#print axioms Collatz.BandRecord.allowance
#print axioms Collatz.BandRecord.high_budget
#print axioms Collatz.BandRecord.fresh_budget
#print axioms Collatz.BandRecord.close
#print axioms Collatz.BandRecord.window
#print axioms Collatz.BandRecord.first_hit
#print axioms Collatz.BandRecord.fresh_falls
#print axioms Collatz.BandRecord.Aligned.running
#print axioms Collatz.BandRecord.Aligned.simultaneous
#print axioms Collatz.BandRecord.aligned
#print axioms Collatz.BandRecord.running
#print axioms Collatz.BandRecord.simultaneous
#print axioms Collatz.ClassImage.predecessor
#print axioms Collatz.ClassImage.two
#print axioms Collatz.ClassImage.all_after_two
#print axioms Collatz.ClassImage.point_bits
#print axioms Collatz.ClassImage.max_witness
#print axioms Collatz.ClassImage.five_bit_index
#print axioms Collatz.BandRecord.simple
#print axioms Collatz.BandRecord.record_bound
#print axioms Collatz.BandRecord.fewest
#print axioms Collatz.BandRecord.all_budgets
#print axioms Collatz.BandRecord.aligned_all
#print axioms Collatz.BandRecord.simultaneous_all
#print axioms Collatz.BandRecord.first_peak
#print axioms Collatz.BandRecord.few_rises
#print axioms Collatz.BandRecord.many_rises
#print axioms Collatz.BandRecord.Simple.inj
#print axioms Collatz.BandRecord.count_small
#print axioms Collatz.BandRecord.charge_le
#print axioms Collatz.BandRecord.charges
#print axioms Collatz.BandRecord.geometric
#print axioms Collatz.BandRecord.total_charge
#print axioms Collatz.BandRecord.arc_at_500
#print axioms Collatz.BandRecord.all_depths
#print axioms Collatz.BandRecord.first_peak_any_depth
#print axioms Collatz.BandRecord.enough_time
#print axioms Collatz.BandRecord.time_lower
#print axioms Collatz.BandRecord.later
#print axioms Collatz.BandRecord.time_upper
#print axioms Collatz.BandRecord.time_envelope
#print axioms Collatz.BandRecord.latest_mono
#print axioms Collatz.BandRecord.by_budget
#print axioms Collatz.BandRecord.record_bound_500
#print axioms Collatz.Thin.small_finishes
#print axioms Collatz.FallClock.last_one
#print axioms Collatz.FallClock.terminal_time
#print axioms Collatz.FallClock.uniform
#print axioms Collatz.FallClock.two_from_here
#print axioms Collatz.FallClock.high_time
#print axioms Collatz.FallClock.finish_by
#print axioms Collatz.FallClock.one_entry
#print axioms Collatz.FallClock.eventually_two
#print axioms Collatz.FallClock.hit_clock
#print axioms Collatz.FallClock.one_at_tick
#print axioms Collatz.FallClock.dMax_one
#print axioms Collatz.FallClock.finished_iff_max
#print axioms Collatz.FallClock.first_exists
#print axioms Collatz.FallClock.FirstOne.le
#print axioms Collatz.FallClock.tick_one
#print axioms Collatz.FallClock.arrived
#print axioms Collatz.FallClock.padded_bound
#print axioms Collatz.FallClock.last_step
#print axioms Collatz.FallClock.last_inc
#print axioms Collatz.FallClock.last_cases
#print axioms Collatz.FallClock.one_or_two
#print axioms Collatz.FallClock.last_arrival
#print axioms Collatz.FallClock.last_test
#print axioms Collatz.FallClock.offset
#print axioms Collatz.FallClock.joint
#print axioms Collatz.FallClock.terminal_ratio
#print axioms Collatz.FallClock.terminal_order
#print axioms Collatz.FallClock.clocks_ordered
#print axioms Collatz.FallClock.offset_gap
#print axioms Collatz.FallClock.two_more
#print axioms Collatz.FallClock.longest
#print axioms Collatz.FallClock.arrival_spec
#print axioms Collatz.FallClock.terminal_five
#print axioms Collatz.FallClock.five_latest
#print axioms Collatz.FallClock.separated_maxima
#print axioms Collatz.Modification.count_by_weight
