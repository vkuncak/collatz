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
import Collatz.ClockLimits
import Collatz.EventualShift
import Collatz.ClockLap
import Collatz.WordShape
import Collatz.PeakPosition
import Collatz.OneClimb
import Collatz.WordComparison
import Collatz.PeakRecords
import Collatz.IntegerScore
import Collatz.CoefficientSearch
import Collatz.RecordScores
import Collatz.SmallScores
import Collatz.DyadicPair
import Collatz.BandFilter
import Collatz.RecordTree
import Collatz.RecordCount
import Collatz.RecordNodes
import Collatz.AboveBand
import Collatz.FirstRows
import Collatz.NewStates
import Collatz.FirstBand
import Collatz.VolumeHeight
import Collatz.SameRate
import Collatz.IndexRate
import Collatz.InverseProfile
import Collatz.ProfileVolume
import Collatz.DiscoveryWidth
import Collatz.TernaryProfile
import Collatz.WordCredit
import Collatz.WordRoot
import Collatz.HeightTable
import Collatz.RootPath
import Collatz.HeightShare
import Collatz.DiscoveryHeight
import Collatz.FourGroups
import Collatz.OnePeriod
import Collatz.ThreeHigh
import Collatz.HighWindow
import Collatz.BoundaryTime
import Collatz.HighSplit
import Collatz.HeightFactors
import Collatz.BestCut
import Collatz.TimeAndHeight
import Collatz.PowerSample
import Collatz.PrefixOrder
import Collatz.SourceDigits
import Collatz.PowerLimit
import Collatz.BalancedRows
import Collatz.QuietRows
import Collatz.PairWeights
import Collatz.HeightNeighbors
import Collatz.ReachRight
import Collatz.IsolatedRows
import Collatz.HeightFilters
import Collatz.PeakValues
import Collatz.FewFalls
import Collatz.TwoLongRuns
import Collatz.WidePeaks
import Collatz.PadClimbs
import Collatz.FallDigits
import Collatz.FiberCarry
import Collatz.CarryRank
import Collatz.LongDigit
import Collatz.MeetingDigits
import Collatz.PairedCarries
import Collatz.LoopSpacing
import Collatz.FourFalls
import Collatz.TopFraction
import Collatz.ZeroDigit
import Collatz.HiddenDigits
import Collatz.BlockSources
import Collatz.MissingValues
import Collatz.ForcedEnd
import Collatz.FirstLoss
import Collatz.InverseLengths
import Collatz.FirstTime
import Collatz.ArrivalGaps
import Collatz.SyracuseCost
import Collatz.ExactCosts
import Collatz.LastGap
import Collatz.FirstCompanion
import Collatz.BinaryDelays
import Collatz.DelayedRecords
import Collatz.RecordCompanion
import Collatz.PathOrder
import Collatz.BestSource
import Collatz.BestProfile
import Collatz.WordTest
import Collatz.FreeTest
import Collatz.WordChoice
import Collatz.WinnerWord
import Collatz.WinningColumn
import Collatz.NewRival
import Collatz.PairOffset
import Collatz.WinningMass
import Collatz.WinningRows
import Collatz.WaitingRows
import Collatz.PowerRows
import Collatz.FirstWinner
import Collatz.CopyGap
import Collatz.RisingFloor
import Collatz.MarginCode
import Collatz.PartialPeriod
import Collatz.OnlyVisit
import Collatz.CornerRule
import Collatz.DueCopies
import Collatz.FirstSquares
import Collatz.WholeLayers
import Collatz.ProfileSums
import Collatz.ThreeSums
import Collatz.FixedRivals
import Collatz.CopyCutoff
import Collatz.CopyPrefix
import Collatz.ScreenRivals
import Collatz.RivalRange
import Collatz.SmallRivals
import Collatz.TestCopies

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
#print axioms Collatz.FallClock.repeat_bounded
#print axioms Collatz.FallClock.bounded_iff_repeat
#print axioms Collatz.FallClock.bounded_or_escaping
#print axioms Collatz.FallClock.height_cost
#print axioms Collatz.FallClock.at_most_double
#print axioms Collatz.FallClock.rises_needed
#print axioms Collatz.FallClock.fades_of_bounded
#print axioms Collatz.FallClock.escape_product
#print axioms Collatz.FallClock.multiplier_later
#print axioms Collatz.FallClock.grows_of_escape
#print axioms Collatz.FallClock.opposite
#print axioms Collatz.FallClock.fades_iff
#print axioms Collatz.FallClock.grows_iff
#print axioms Collatz.FallClock.loop_of_miss
#print axioms Collatz.FallClock.loop_iff
#print axioms Collatz.FallClock.trichotomy
#print axioms Collatz.Sequences.level
#print axioms Collatz.Sequences.stride_level
#print axioms Collatz.Sequences.Shift.times
#print axioms Collatz.Sequences.Shift.max_right
#print axioms Collatz.Sequences.Shift.maximum
#print axioms Collatz.Sequences.Shift.same_rate
#print axioms Collatz.Sequences.Shift.rate_le
#print axioms Collatz.FallClock.time_add
#print axioms Collatz.FallClock.Returns.forward
#print axioms Collatz.FallClock.Returns.many
#print axioms Collatz.FallClock.Returns.shift
#print axioms Collatz.FallClock.Lap.scale
#print axioms Collatz.FallClock.Lap.shortcut
#print axioms Collatz.FallClock.Lap.lengths
#print axioms Collatz.FallClock.FollowsLap.maximum
#print axioms Collatz.FallClock.row_repeat
#print axioms Collatz.FallClock.one_row
#print axioms Collatz.FallClock.band_lap
#print axioms Collatz.FallClock.greatest_rate
#print axioms Collatz.FallClock.shift_test
#print axioms Collatz.FallClock.bounded_iff_shift
#print axioms Collatz.FallClock.loop_rate
#print axioms Collatz.FallClock.other_iff_shift
#print axioms Collatz.WordShape.firstMax_spec
#print axioms Collatz.WordShape.peak_spec
#print axioms Collatz.WordShape.miss_balance
#print axioms Collatz.WordShape.distance_spec
#print axioms Collatz.WordShape.cut_left
#print axioms Collatz.WordShape.cut_right
#print axioms Collatz.WordShape.distance_add
#print axioms Collatz.WordShape.Window.adjoin_falls
#print axioms Collatz.WordShape.Window.adjoin_rises
#print axioms Collatz.WordShape.suffix
#print axioms Collatz.WordShape.from_end
#print axioms Collatz.WordShape.prefix_bound
#print axioms Collatz.WordShape.from_start
#print axioms Collatz.WordShape.Window.lower
#print axioms Collatz.WordShape.of_cuts
#print axioms Collatz.WordShape.peak_from_end
#print axioms Collatz.WordShape.peak_from_start
#print axioms Collatz.WordShape.Window.exact_iff
#print axioms Collatz.WordShape.sorted_iff
#print axioms Collatz.WordShape.weight_lt_iff
#print axioms Collatz.WordShape.weight_gt_iff
#print axioms Collatz.WordShape.odd_ne_even
#print axioms Collatz.WordShape.coefficient_spec
#print axioms Collatz.WordShape.increases
#print axioms Collatz.WordShape.excess_pos
#print axioms Collatz.WordShape.bracket
#print axioms Collatz.WordShape.early_peak
#print axioms Collatz.WordShape.location
#print axioms Collatz.WordShape.exact_time
#print axioms Collatz.WordShape.peak_simple
#print axioms Collatz.WordShape.weight_max
#print axioms Collatz.WordShape.weighted_lower
#print axioms Collatz.WordShape.weighted_upper
#print axioms Collatz.WordShape.three_times
#print axioms Collatz.WordShape.twenty_seven
#print axioms Collatz.WordShape.minus_one
#print axioms Collatz.WordShape.allowed
#print axioms Collatz.WordShape.one_climb
#print axioms Collatz.WordShape.climb_time
#print axioms Collatz.WordShape.climb_first
#print axioms Collatz.WordShape.admissible_length
#print axioms Collatz.WordShape.unique_climb
#print axioms Collatz.WordShape.example_151
#print axioms Collatz.WordComparison.ratio
#print axioms Collatz.WordComparison.gap_cost
#print axioms Collatz.WordComparison.price
#print axioms Collatz.WordComparison.miss
#print axioms Collatz.WordComparison.bigger
#print axioms Collatz.WordComparison.accurate
#print axioms Collatz.WordComparison.Accurate.higher_floor
#print axioms Collatz.WordComparison.Accurate.comparison
#print axioms Collatz.WordComparison.subfloor
#print axioms Collatz.WordComparison.Accurate.pair
#print axioms Collatz.WordComparison.Accurate.strict
#print axioms Collatz.WordComparison.Accurate.near
#print axioms Collatz.WordComparison.Accurate.peak
#print axioms Collatz.WordComparison.candidate_le
#print axioms Collatz.WordComparison.candidate_mono
#print axioms Collatz.WordComparison.Accurate.covers
#print axioms Collatz.WordComparison.running_spec
#print axioms Collatz.WordComparison.block_le
#print axioms Collatz.WordComparison.running_mono
#print axioms Collatz.WordComparison.record_spec
#print axioms Collatz.WordComparison.Accurate.winner
#print axioms Collatz.WordComparison.Accurate.first_block
#print axioms Collatz.WordComparison.Accurate.extend
#print axioms Collatz.WordComparison.score_add
#print axioms Collatz.WordComparison.score_one
#print axioms Collatz.WordComparison.Separates.later
#print axioms Collatz.WordComparison.Separates.best_eq
#print axioms Collatz.WordComparison.score_bound
#print axioms Collatz.WordComparison.Separates.block
#print axioms Collatz.WordComparison.by_score
#print axioms Collatz.WordComparison.score_71_range
#print axioms Collatz.WordComparison.score_64_range
#print axioms Collatz.WordComparison.drops
#print axioms Collatz.WordComparison.Accurate.next
#print axioms Collatz.WordComparison.Accurate.search
#print axioms Collatz.WordComparison.seven_later
#print axioms Collatz.WordComparison.high_winner
#print axioms Collatz.WordComparison.Accurate.records
#print axioms Collatz.WordComparison.RecordScores.block
#print axioms Collatz.WordComparison.ExitBy.records
#print axioms Collatz.WordComparison.scan_sound
#print axioms Collatz.WordComparison.small_records
#print axioms Collatz.BandRecord.minus_pos
#print axioms Collatz.BandRecord.pair_sum
#print axioms Collatz.BandRecord.companion
#print axioms Collatz.BandRecord.prefix_ceiling
#print axioms Collatz.BandRecord.ceiling_scaled
#print axioms Collatz.BandRecord.parity_pair
#print axioms Collatz.BandRecord.parity_split
#print axioms Collatz.BandRecord.by_count
#print axioms Collatz.BandRecord.order_iff
#print axioms Collatz.BandRecord.growing_after
#print axioms Collatz.BandRecord.Room.more
#print axioms Collatz.BandRecord.room_of_record
#print axioms Collatz.BandRecord.potential
#print axioms Collatz.BandRecord.filtered_eq
#print axioms Collatz.BandRecord.room_iff
#print axioms Collatz.BandRecord.possible_step
#print axioms Collatz.BandRecord.lift_counts
#print axioms Collatz.BandRecord.possible_lift
#print axioms Collatz.BandRecord.tree_eq
#print axioms Collatz.BandRecord.mem_starts
#print axioms Collatz.BandRecord.bestOn_le
#print axioms Collatz.BandRecord.records_eq
#print axioms Collatz.BandRecord.late_possible
#print axioms Collatz.BandRecord.late_starts
#print axioms Collatz.BandRecord.Growing.slope
#print axioms Collatz.BandRecord.tree_size
#print axioms Collatz.BandRecord.starts_size
#print axioms Collatz.BandRecord.grow_step
#print axioms Collatz.BandRecord.grow_lift
#print axioms Collatz.BandRecord.two_lifts
#print axioms Collatz.BandRecord.total_step
#print axioms Collatz.BandRecord.paths_first
#print axioms Collatz.BandRecord.paths_zero
#print axioms Collatz.BandRecord.paths_step
#print axioms Collatz.BandRecord.starts_count
#print axioms Collatz.BandRecord.truncate
#print axioms Collatz.BandRecord.paths_above
#print axioms Collatz.BandRecord.row_spec
#print axioms Collatz.BandRecord.sizeAt_eq
#print axioms Collatz.BandRecord.child_state
#print axioms Collatz.BandRecord.node_ok
#print axioms Collatz.BandRecord.nodes_eq
#print axioms Collatz.BandRecord.at_cut
#print axioms Collatz.BandRecord.suffix_bound
#print axioms Collatz.BandRecord.covers_list
#print axioms Collatz.BandRecord.Below.weaken
#print axioms Collatz.BandRecord.certificate_bound
#print axioms Collatz.BandRecord.certified
#print axioms Collatz.BandRecord.Growing.stay
#print axioms Collatz.BandRecord.Growing.lift
#print axioms Collatz.BandRecord.launch_spec
#print axioms Collatz.BandRecord.launch_works
#print axioms Collatz.BandRecord.mem_survivors
#print axioms Collatz.BandRecord.mem_active
#print axioms Collatz.BandRecord.active_eq
#print axioms Collatz.BandRecord.survivors_lower
#print axioms Collatz.BandRecord.survivors_upper
#print axioms Collatz.FirstRows.initial
#print axioms Collatz.FirstRows.First.prefix
#print axioms Collatz.FirstRows.First.outside
#print axioms Collatz.FirstRows.First.unique
#print axioms Collatz.FirstRows.first_of
#print axioms Collatz.FirstRows.Meet.refl
#print axioms Collatz.FirstRows.Meet.symm
#print axioms Collatz.FirstRows.Meet.trans
#print axioms Collatz.FirstRows.Permanent.escapes
#print axioms Collatz.FirstRows.Permanent.unique
#print axioms Collatz.FirstRows.stable
#print axioms Collatz.FirstRows.finite_bound
#print axioms Collatz.FirstRows.finite_table
#print axioms Collatz.FirstRows.representative
#print axioms Collatz.FirstRows.Meet.escapes
#print axioms Collatz.FirstRows.none_iff
#print axioms Collatz.FirstRows.mem_rows
#print axioms Collatz.FirstRows.mem_layer
#print axioms Collatz.FirstRows.unique_rows
#print axioms Collatz.FirstRows.unique_layer
#print axioms Collatz.FirstRows.mem_seen
#print axioms Collatz.FirstRows.all_seen
#print axioms Collatz.FirstRows.unique_seen
#print axioms Collatz.FirstRows.width_anti
#print axioms Collatz.FirstRows.increment
#print axioms Collatz.FirstRows.rate_exists
#print axioms Collatz.FirstRows.Rate.unique
#print axioms Collatz.FirstRows.Rate.affine
#print axioms Collatz.FirstRows.Rate.permanent
#print axioms Collatz.FirstRows.Rate.lower
#print axioms Collatz.FirstRows.rate_zero
#print axioms Collatz.FirstRows.flat_iff
#print axioms Collatz.FirstRows.Rate.compare
#print axioms Collatz.FirstRows.Rate.mono
#print axioms Collatz.FirstRows.First.band
#print axioms Collatz.FirstRows.First.above
#print axioms Collatz.FirstRows.First.simple
#print axioms Collatz.FirstRows.width_bound
#print axioms Collatz.FirstRows.band_rate
#print axioms Collatz.FirstRows.band_flat
#print axioms Collatz.FirstRows.maximum_iff
#print axioms Collatz.FirstRows.initial_volume
#print axioms Collatz.FirstRows.volume_lower
#print axioms Collatz.FirstRows.volume_upper
#print axioms Collatz.FirstRows.width_height
#print axioms Collatz.FirstRows.cover_size
#print axioms Collatz.FirstRows.in_cover
#print axioms Collatz.FirstRows.volume_cap
#print axioms Collatz.FirstRows.volume_growth
#print axioms Collatz.FirstRows.width_cap
#print axioms Collatz.FirstRows.bounded_of_low
#print axioms Collatz.FirstRows.low_iff
#print axioms Collatz.FirstRows.Rate.forces_height
#print axioms Collatz.FirstRows.fall_at
#print axioms Collatz.FirstRows.follow_fall
#print axioms Collatz.FirstRows.fall_meet
#print axioms Collatz.FirstRows.fall_escape
#print axioms Collatz.FirstRows.meet_reaches
#print axioms Collatz.FirstRows.shortcut_zero
#print axioms Collatz.FirstRows.landing_meet
#print axioms Collatz.FirstRows.landing_escape
#print axioms Collatz.FirstRows.same_rate
#print axioms Collatz.FirstRows.three_clocks
#print axioms Collatz.FirstRows.fall_hull
#print axioms Collatz.FirstRows.landing_hull
#print axioms Collatz.FirstRows.index_escape
#print axioms Collatz.FirstRows.section_stop
#print axioms Collatz.FirstRows.same_index
#print axioms Collatz.FirstRows.index_meet
#print axioms Collatz.FirstRows.index_upper
#print axioms Collatz.FirstRows.unit_forward
#print axioms Collatz.FirstRows.double_back
#print axioms Collatz.FirstRows.section_mate
#print axioms Collatz.FirstRows.index_lower
#print axioms Collatz.FirstRows.preimages
#print axioms Collatz.FirstRows.seen_succ
#print axioms Collatz.FirstRows.profile_exact
#print axioms Collatz.FirstRows.profile_bounds
#print axioms Collatz.FirstRows.profile_period
#print axioms Collatz.FirstRows.profile_mod
#print axioms Collatz.FirstRows.residue_count
#print axioms Collatz.FirstRows.volume_mono
#print axioms Collatz.FirstRows.below_mono
#print axioms Collatz.FirstRows.aligned
#print axioms Collatz.FirstRows.aligned_below
#print axioms Collatz.FirstRows.sum_scale
#print axioms Collatz.FirstRows.aligned_volume
#print axioms Collatz.FirstRows.First.large
#print axioms Collatz.FirstRows.First.stays
#print axioms Collatz.FirstRows.active_residue
#print axioms Collatz.FirstRows.width_cover
#print axioms Collatz.FirstRows.active_twenty
#print axioms Collatz.FirstRows.width_twenty
#print axioms Collatz.FirstRows.extra
#print axioms Collatz.FirstRows.blocks
#print axioms Collatz.FirstRows.tail_volume
#print axioms Collatz.FirstRows.below_increment
#print axioms Collatz.FirstRows.below_extra
#print axioms Collatz.FirstRows.Chart.run_pack
#print axioms Collatz.FirstRows.Chart.run_digit
#print axioms Collatz.FirstRows.Chart.run_twice
#print axioms Collatz.FirstRows.Chart.run_scale
#print axioms Collatz.FirstRows.Chart.run_floor
#print axioms Collatz.FirstRows.Chart.run_join
#print axioms Collatz.FirstRows.Chart.run_next
#print axioms Collatz.FirstRows.Chart.correct
#print axioms Collatz.FirstRows.Chart.triple
#print axioms Collatz.FirstRows.Chart.total_correct
#print axioms Collatz.FirstRows.Chart.mass_eq
#print axioms Collatz.FirstRows.Chart.compute
#print axioms Collatz.FirstRows.mass_twelve
#print axioms Collatz.FirstRows.count_twelve
#print axioms Collatz.ResidueProduct.allowance_step
#print axioms Collatz.ResidueProduct.allowance_min
#print axioms Collatz.ResidueProduct.ones_rise
#print axioms Collatz.ResidueProduct.ones_fall
#print axioms Collatz.ResidueProduct.Credit.length
#print axioms Collatz.ResidueProduct.Credit.correction
#print axioms Collatz.ResidueProduct.C_inj
#print axioms Collatz.ResidueProduct.mod_dvd
#print axioms Collatz.ResidueProduct.Credit.four
#print axioms Collatz.ResidueProduct.Credit.separate
#print axioms Collatz.ResidueProduct.residue_lt
#print axioms Collatz.ResidueProduct.root_iff
#print axioms Collatz.ResidueProduct.root_residue
#print axioms Collatz.ResidueProduct.Root.suffix
#print axioms Collatz.ResidueProduct.Root.even
#print axioms Collatz.ResidueProduct.Root.odd
#print axioms Collatz.ResidueProduct.Root.profile_le
#print axioms Collatz.FirstRows.eight_starts
#print axioms Collatz.FirstRows.two_columns
#print axioms Collatz.ResidueProduct.Line.root
#print axioms Collatz.ResidueProduct.line_false
#print axioms Collatz.ResidueProduct.line_true
#print axioms Collatz.ResidueProduct.Root.line
#print axioms Collatz.ResidueProduct.Line.orbit_eq
#print axioms Collatz.ResidueProduct.count_rises
#print axioms Collatz.ResidueProduct.shifted_numerator
#print axioms Collatz.ResidueProduct.Line.matches
#print axioms Collatz.ResidueProduct.Line.periods
#print axioms Collatz.ResidueProduct.first_and_all
#print axioms Collatz.ResidueProduct.correction_lt
#print axioms Collatz.ResidueProduct.path_word
#print axioms Collatz.ResidueProduct.seen_word
#print axioms Collatz.ResidueProduct.profile_witness
#print axioms Collatz.ResidueProduct.sixteen
#print axioms Collatz.FirstRows.split_sixteen
#print axioms Collatz.FirstRows.kept_iff
#print axioms Collatz.FirstRows.discovery_example
#print axioms Collatz.FirstRows.higher_cut
#print axioms Collatz.FirstRows.four_sums
#print axioms Collatz.ResidueProduct.endpoint_bounds
#print axioms Collatz.ResidueProduct.endpoint_hits
#print axioms Collatz.ResidueProduct.Line.slot
#print axioms Collatz.ResidueProduct.endpoint_seen
#print axioms Collatz.ResidueProduct.endpoint_unique
#print axioms Collatz.ResidueProduct.five_witnesses
#print axioms Collatz.ResidueProduct.Line.bound
#print axioms Collatz.ResidueProduct.full_shift
#print axioms Collatz.ResidueProduct.Line.full
#print axioms Collatz.ResidueProduct.high_rises
#print axioms Collatz.ResidueProduct.high_only
#print axioms Collatz.ResidueProduct.last_value
#print axioms Collatz.ResidueProduct.top_three
#print axioms Collatz.ResidueProduct.fourth
#print axioms Collatz.ResidueProduct.Line.window
#print axioms Collatz.FirstRows.high_member
#print axioms Collatz.FirstRows.earlier_subset
#print axioms Collatz.FirstRows.top_by_time
#print axioms Collatz.FirstRows.later_member
#print axioms Collatz.FirstRows.high_split
#print axioms Collatz.FirstRows.raised_early
#print axioms Collatz.FirstRows.raised_later
#print axioms Collatz.FirstRows.double_example
#print axioms Collatz.FirstRows.cheaper_loss
#print axioms Collatz.FirstRows.cheaper_total
#print axioms Collatz.FirstRows.price_example
#print axioms Collatz.FirstRows.eight_steps_left
#print axioms Collatz.FirstRows.top_times
#print axioms Collatz.FirstRows.top_layers
#print axioms Collatz.FirstRows.three_votes
#print axioms Collatz.ResidueProduct.Precedes.le
#print axioms Collatz.ResidueProduct.Precedes.trans
#print axioms Collatz.ResidueProduct.Precedes.irrefl
#print axioms Collatz.ResidueProduct.priority
#print axioms Collatz.ResidueProduct.Precedes.append
#print axioms Collatz.ResidueProduct.covers_iff
#print axioms Collatz.ResidueProduct.Line.append
#print axioms Collatz.ResidueProduct.Line.split
#print axioms Collatz.ResidueProduct.Covers.append
#print axioms Collatz.ResidueProduct.shift_ceiling
#print axioms Collatz.ResidueProduct.source_lt
#print axioms Collatz.ResidueProduct.Line.source
#print axioms Collatz.ResidueProduct.source_path
#print axioms Collatz.ResidueProduct.source_inj
#print axioms Collatz.ResidueProduct.source_join
#print axioms Collatz.ResidueProduct.source_example
#print axioms Collatz.FirstRows.squares_and_cubes
#print axioms Collatz.Neighbors.four_five
#print axioms Collatz.Neighbors.Met.lift
#print axioms Collatz.Neighbors.met_mod
#print axioms Collatz.Neighbors.Met.later
#print axioms Collatz.Neighbors.two_lifts
#print axioms Collatz.Neighbors.same_lift
#print axioms Collatz.Neighbors.quiet_step
#print axioms Collatz.Neighbors.quiet_lift
#print axioms Collatz.Neighbors.same_next
#print axioms Collatz.Neighbors.mod_digit
#print axioms Collatz.Neighbors.read_bit
#print axioms Collatz.Neighbors.parity_prefix
#print axioms Collatz.Neighbors.Quiet.congruent
#print axioms Collatz.Neighbors.cancel_common
#print axioms Collatz.Neighbors.Quiet.equal_counts
#print axioms Collatz.Neighbors.square_scale
#print axioms Collatz.Neighbors.banked_le
#print axioms Collatz.Neighbors.square_step
#print axioms Collatz.Neighbors.product_step
#print axioms Collatz.Neighbors.three_rounds
#print axioms Collatz.Neighbors.eight_pairs
#print axioms Collatz.Neighbors.shifted_path
#print axioms Collatz.Neighbors.path_count
#print axioms Collatz.Neighbors.offset
#print axioms Collatz.Neighbors.right_bound
#print axioms Collatz.Neighbors.right_example
#print axioms Collatz.Neighbors.standsOut_iff
#print axioms Collatz.Neighbors.two_peaks
#print axioms Collatz.Neighbors.second_example
#print axioms Collatz.Neighbors.peakValues_iff
#print axioms Collatz.Neighbors.first_occurrences
#print axioms Collatz.Neighbors.peakValues_nodup
#print axioms Collatz.Neighbors.peak_sample
#print axioms Collatz.Neighbors.span_zero
#print axioms Collatz.Neighbors.span_step
#print axioms Collatz.Neighbors.span_pos
#print axioms Collatz.Neighbors.close_multiple
#print axioms Collatz.Neighbors.close_first
#print axioms Collatz.Neighbors.close_scale
#print axioms Collatz.Neighbors.close_after
#print axioms Collatz.Neighbors.few_exact
#print axioms Collatz.Neighbors.few_side
#print axioms Collatz.Neighbors.twoRuns_iff
#print axioms Collatz.Neighbors.match_first
#print axioms Collatz.Neighbors.fall_shift
#print axioms Collatz.Neighbors.mismatch
#print axioms Collatz.Neighbors.rival_falls
#print axioms Collatz.Neighbors.fall_gap
#print axioms Collatz.Neighbors.towers
#print axioms Collatz.Neighbors.window_passes
#print axioms Collatz.Neighbors.one_count_one_height
#print axioms Collatz.Neighbors.twoRuns.margins
#print axioms Collatz.Neighbors.insideBand.size
#print axioms Collatz.Neighbors.insideBand.neighbor
#print axioms Collatz.Neighbors.peakStart_spec
#print axioms Collatz.Neighbors.upper_band_iff
#print axioms Collatz.Neighbors.upper_band_same
#print axioms Collatz.Neighbors.last_two
#print axioms Collatz.Neighbors.two_deadlines
#print axioms Collatz.Neighbors.near_239
#print axioms Collatz.Neighbors.wide_peak
#print axioms Collatz.Neighbors.times_three
#print axioms Collatz.Neighbors.enough_time
#print axioms Collatz.Neighbors.growing_peak
#print axioms Collatz.Neighbors.top_pair
#print axioms Collatz.Neighbors.pad_example
#print axioms Collatz.Neighbors.after_stats
#print axioms Collatz.Neighbors.pad_stats
#print axioms Collatz.Neighbors.after_inj
#print axioms Collatz.Neighbors.pad_inj
#print axioms Collatz.Neighbors.after_shape
#print axioms Collatz.Neighbors.pad_shape
#print axioms Collatz.Neighbors.upper_start_size
#print axioms Collatz.Neighbors.upper_path
#print axioms Collatz.Neighbors.upper_start_inj
#print axioms Collatz.Neighbors.upper_falls
#print axioms Collatz.Neighbors.prefix_falls
#print axioms Collatz.Neighbors.prefix_runs
#print axioms Collatz.Neighbors.padded_runs
#print axioms Collatz.Neighbors.prominent_of_runs
#print axioms Collatz.Neighbors.stretch_length
#print axioms Collatz.Neighbors.short_word_peak
#print axioms Collatz.Neighbors.peak_height_inj
#print axioms Collatz.Neighbors.in_upper_band
#print axioms Collatz.Fibers.read_example
#print axioms Collatz.Fibers.totals
#print axioms Collatz.Fibers.more_rise
#print axioms Collatz.Fibers.more_fall
#print axioms Collatz.Fibers.final_falls
#print axioms Collatz.Fibers.all_falls
#print axioms Collatz.Fibers.assembled
#print axioms Collatz.Fibers.levels_assemble
#print axioms Collatz.Fibers.assemble_more
#print axioms Collatz.Fibers.legal_more
#print axioms Collatz.Fibers.normal
#print axioms Collatz.Fibers.levels_length
#print axioms Collatz.Fibers.zero_C
#print axioms Collatz.Fibers.digits_value
#print axioms Collatz.Fibers.col_value
#print axioms Collatz.Fibers.same_residue
#print axioms Collatz.Fibers.output_value
#print axioms Collatz.Fibers.output_eq
#print axioms Collatz.Fibers.two_sources
#print axioms Collatz.Fibers.difference_pair
#print axioms Collatz.Fibers.three_cancel
#print axioms Collatz.Fibers.take_carry
#print axioms Collatz.Fibers.passes
#print axioms Collatz.Fibers.test_output
#print axioms Collatz.Fibers.fits
#print axioms Collatz.Fibers.carry_size
#print axioms Collatz.Fibers.next_size
#print axioms Collatz.Fibers.six_test
#print axioms Collatz.Fibers.lower_rank
#print axioms Collatz.Fibers.upper_rank
#print axioms Collatz.Fibers.below_cap
#print axioms Collatz.Fibers.distance_lt
#print axioms Collatz.Fibers.twos_room
#print axioms Collatz.Fibers.move_difference
#print axioms Collatz.Fibers.same_level
#print axioms Collatz.Fibers.rank_drops
#print axioms Collatz.Fibers.leaving
#print axioms Collatz.Fibers.on_loop
#print axioms Collatz.Fibers.sum_zero
#print axioms Collatz.Fibers.copies_succ
#print axioms Collatz.Fibers.off_loop_pos
#print axioms Collatz.Fibers.dies
#print axioms Collatz.Fibers.same_at_loop
#print axioms Collatz.Fibers.stable
#print axioms Collatz.Fibers.stable_inside
#print axioms Collatz.Fibers.long_digit
#print axioms Collatz.Fibers.cancel_head
#print axioms Collatz.Fibers.repeat_legal
#print axioms Collatz.Fibers.repeat_pass
#print axioms Collatz.Fibers.first_carry
#print axioms Collatz.Fibers.bridge
#print axioms Collatz.Fibers.zero_digits
#print axioms Collatz.Fibers.tail_two
#print axioms Collatz.Fibers.cross_two
#print axioms Collatz.Fibers.end_three
#print axioms Collatz.Fibers.tail_three
#print axioms Collatz.Fibers.cross_three
#print axioms Collatz.Fibers.legal_weaken
#print axioms Collatz.Fibers.one_inj
#print axioms Collatz.Fibers.pass_swap
#print axioms Collatz.Fibers.lower_or_two
#print axioms Collatz.Fibers.both_two
#print axioms Collatz.Fibers.triple_two
#print axioms Collatz.Fibers.loop_iff
#print axioms Collatz.Fibers.move_iff
#print axioms Collatz.Fibers.move_bound
#print axioms Collatz.Fibers.move_rank
#print axioms Collatz.Fibers.times_three
#print axioms Collatz.Fibers.pow_div
#print axioms Collatz.Fibers.raised_div
#print axioms Collatz.Fibers.move_aligned
#print axioms Collatz.Fibers.odd_gap
#print axioms Collatz.Fibers.move_zero
#print axioms Collatz.Fibers.travels_then
#print axioms Collatz.Fibers.travels_bound
#print axioms Collatz.Fibers.travels_rank
#print axioms Collatz.Fibers.travels_different
#print axioms Collatz.Fibers.unequal_loop
#print axioms Collatz.Fibers.first_move
#print axioms Collatz.Fibers.translated_move
#print axioms Collatz.Fibers.turned_move
#print axioms Collatz.Fibers.orient_move
#print axioms Collatz.Fibers.entrance_start
#print axioms Collatz.Fibers.entrance_move
#print axioms Collatz.Fibers.ledge_loops
#print axioms Collatz.Fibers.ledge_floor
#print axioms Collatz.Fibers.switch_loop
#print axioms Collatz.Fibers.in_moves
#print axioms Collatz.Fibers.pass_survives
#print axioms Collatz.Fibers.first_allowed
#print axioms Collatz.Fibers.forced_after_four
#print axioms Collatz.Fibers.low_more
#print axioms Collatz.Fibers.low_length
#print axioms Collatz.Fibers.low_legal
#print axioms Collatz.Fibers.remaining_four
#print axioms Collatz.Fibers.tail_four
#print axioms Collatz.Fibers.cross_four
#print axioms Collatz.Fibers.other_legal
#print axioms Collatz.Fibers.other_length
#print axioms Collatz.Fibers.other_pass
#print axioms Collatz.Fibers.other_bridge
#print axioms Collatz.Fibers.four_distinct
#print axioms Collatz.Fibers.shifted_max
#print axioms Collatz.Fibers.marked_iff
#print axioms Collatz.Fibers.same_digits_value
#print axioms Collatz.Fibers.SameDigits.refl
#print axioms Collatz.Fibers.SameDigits.symm
#print axioms Collatz.Fibers.SameDigits.trans
#print axioms Collatz.Fibers.SameDigits.cons
#print axioms Collatz.Fibers.SameDigits.oddCopy
#print axioms Collatz.Fibers.OddCopy.cons
#print axioms Collatz.Fibers.two_at_three
#print axioms Collatz.Fibers.last_parity
#print axioms Collatz.Fibers.repeat_last
#print axioms Collatz.Fibers.repeat_end_legal
#print axioms Collatz.Fibers.even_repeat
#print axioms Collatz.Fibers.lower_copy
#print axioms Collatz.Fibers.two_digit_shift
#print axioms Collatz.Fibers.zero_tail
#print axioms Collatz.Fibers.raised_copy
#print axioms Collatz.Fibers.hidden_constant
#print axioms Collatz.Fibers.hidden_list
#print axioms Collatz.Fibers.no_after_one
#print axioms Collatz.Fibers.no_zero_small
#print axioms Collatz.Fibers.special_hidden
#print axioms Collatz.Fibers.hidden_iff
#print axioms Collatz.Fibers.block_source
#print axioms Collatz.Fibers.read_zero
#print axioms Collatz.Fibers.first_odd
#print axioms Collatz.Fibers.block_digits
#print axioms Collatz.Fibers.digits_block
#print axioms Collatz.Fibers.finish_range
#print axioms Collatz.Fibers.intervals_apart
#print axioms Collatz.Fibers.same_interval
#print axioms Collatz.Fibers.block_falls
#print axioms Collatz.Fibers.equal_finish
#print axioms Collatz.Fibers.odd_iff_copy
#print axioms Collatz.Fibers.odd_representative
#print axioms Collatz.Fibers.missing_range
#print axioms Collatz.Fibers.constant_numerator
#print axioms Collatz.Fibers.special_le
#print axioms Collatz.Fibers.missing_small
#print axioms Collatz.Fibers.equal_mod_of_sum
#print axioms Collatz.Fibers.missing_mod
#print axioms Collatz.Fibers.special_finish
#print axioms Collatz.Fibers.missing_is_lost
#print axioms Collatz.Fibers.missing_row
#print axioms Collatz.Fibers.missing_iff
#print axioms Collatz.Fibers.last_input
#print axioms Collatz.Fibers.falls_end
#print axioms Collatz.Fibers.after_odd
#print axioms Collatz.Fibers.rise_mod
#print axioms Collatz.Fibers.prev_fall
#print axioms Collatz.Fibers.times_two_mod
#print axioms Collatz.Fibers.from_five
#print axioms Collatz.Fibers.from_one
#print axioms Collatz.Fibers.four_falls_or_rise
#print axioms Collatz.Fibers.fourth_residue
#print axioms Collatz.Fibers.peel_rise
#print axioms Collatz.Fibers.only_rise
#print axioms Collatz.Fibers.one_back
#print axioms Collatz.Fibers.three_back
#print axioms Collatz.Fibers.enough_rises
#print axioms Collatz.Fibers.cannot_one
#print axioms Collatz.Fibers.cannot_three
#print axioms Collatz.Fibers.initial_candidate
#print axioms Collatz.Fibers.initial_hit
#print axioms Collatz.Fibers.half_step
#print axioms Collatz.Fibers.one_missing
#print axioms Collatz.Fibers.two_missing
#print axioms Collatz.Fibers.three_path
#print axioms Collatz.Fibers.three_missing
#print axioms Collatz.Fibers.four_missing
#print axioms Collatz.Fibers.low_witness
#print axioms Collatz.Fibers.initial_choice
#print axioms Collatz.Fibers.initial_missing_iff
#print axioms Collatz.Fibers.missing_decreases
#print axioms Collatz.InverseTime.OddStart.any
#print axioms Collatz.InverseTime.UnitStart.odd
#print axioms Collatz.InverseTime.AnyStart.bound
#print axioms Collatz.InverseTime.AnyStart.later
#print axioms Collatz.InverseTime.by_deadline
#print axioms Collatz.InverseTime.First.deadline
#print axioms Collatz.InverseTime.OddStart.prime
#print axioms Collatz.InverseTime.path_digits
#print axioms Collatz.InverseTime.realize
#print axioms Collatz.InverseTime.special_zero
#print axioms Collatz.InverseTime.at_length
#print axioms Collatz.InverseTime.lift_odd
#print axioms Collatz.InverseTime.unit_nearby
#print axioms Collatz.InverseTime.one_predecessor
#print axioms Collatz.InverseTime.unit_predecessor
#print axioms Collatz.InverseTime.unit_bound
#print axioms Collatz.InverseTime.bounded_first
#print axioms Collatz.InverseTime.first_exists
#print axioms Collatz.InverseTime.top_residue
#print axioms Collatz.InverseTime.half_residue
#print axioms Collatz.InverseTime.gates_apart
#print axioms Collatz.InverseTime.climb_source
#print axioms Collatz.InverseTime.at_minimum_size
#print axioms Collatz.InverseTime.half_source
#print axioms Collatz.InverseTime.first_top
#print axioms Collatz.InverseTime.first_half
#print axioms Collatz.InverseTime.First.unique
#print axioms Collatz.InverseTime.gap_cases
#print axioms Collatz.InverseTime.odd_times
#print axioms Collatz.InverseTime.odd_spectrum
#print axioms Collatz.InverseTime.one_rise
#print axioms Collatz.InverseTime.example_seventeen
#print axioms Collatz.InverseTime.twos_split
#print axioms Collatz.InverseTime.split_eq
#print axioms Collatz.InverseTime.odd_map
#print axioms Collatz.InverseTime.divisions_pos
#print axioms Collatz.InverseTime.skip_halves
#print axioms Collatz.InverseTime.division_step
#print axioms Collatz.InverseTime.one_jump
#print axioms Collatz.InverseTime.odd_clock
#print axioms Collatz.InverseTime.next_rise
#print axioms Collatz.InverseTime.cost_iff
#print axioms Collatz.InverseTime.odd_map_cost
#print axioms Collatz.InverseTime.unit_map_cost
#print axioms Collatz.InverseTime.syracuse_spectrum
#print axioms Collatz.InverseTime.last_count
#print axioms Collatz.InverseTime.possible_iff
#print axioms Collatz.InverseTime.possible_odd
#print axioms Collatz.InverseTime.possible_unit
#print axioms Collatz.InverseTime.same_trit
#print axioms Collatz.InverseTime.same_prior
#print axioms Collatz.InverseTime.possible_period
#print axioms Collatz.InverseTime.scan_le
#print axioms Collatz.InverseTime.scan_correct
#print axioms Collatz.InverseTime.depth_two
#print axioms Collatz.InverseTime.depth_three
#print axioms Collatz.InverseTime.UnitStart.plus_six
#print axioms Collatz.InverseTime.UnitStart.pad
#print axioms Collatz.InverseTime.six_suffice
#print axioms Collatz.InverseTime.change_prefix
#print axioms Collatz.InverseTime.every_cost
#print axioms Collatz.InverseTime.every_cost_two
#print axioms Collatz.InverseTime.cost_list
#print axioms Collatz.InverseTime.AnyStart.suffix
#print axioms Collatz.InverseTime.no_final_fall
#print axioms Collatz.InverseTime.no_five_top
#print axioms Collatz.InverseTime.no_five_half
#print axioms Collatz.InverseTime.UnitStart.halve
#print axioms Collatz.InverseTime.UnitStart.rise
#print axioms Collatz.InverseTime.top_costs
#print axioms Collatz.InverseTime.quarter_costs
#print axioms Collatz.InverseTime.LastGap.first
#print axioms Collatz.InverseTime.LastGap.three
#print axioms Collatz.InverseTime.top_rise
#print axioms Collatz.InverseTime.half_rise
#print axioms Collatz.InverseTime.LastGap.classes
#print axioms Collatz.InverseTime.last_gap
#print axioms Collatz.InverseTime.sharp_every_depth
#print axioms Collatz.InverseTime.sharp_two
#print axioms Collatz.InverseTime.after_two
#print axioms Collatz.InverseTime.lower_count
#print axioms Collatz.InverseTime.upper_count
#print axioms Collatz.InverseTime.keep_suffix
#print axioms Collatz.InverseTime.comparison_fits
#print axioms Collatz.InverseTime.companion
#print axioms Collatz.InverseTime.Arrives.odd
#print axioms Collatz.InverseTime.Arrives.unit
#print axioms Collatz.InverseTime.Arrives.two
#print axioms Collatz.InverseTime.Arrives.first_six
#print axioms Collatz.InverseTime.Arrives.failed_row
#print axioms Collatz.InverseTime.Arrives.swap
#print axioms Collatz.InverseTime.then_step
#print axioms Collatz.InverseTime.two_rises
#print axioms Collatz.InverseTime.Arrives.five
#print axioms Collatz.InverseTime.Arrives.six
#print axioms Collatz.InverseTime.Arrives.seven
#print axioms Collatz.InverseTime.ExtendsBits.two
#print axioms Collatz.InverseTime.TwoExtensions.two
#print axioms Collatz.InverseTime.two_delays
#print axioms Collatz.InverseTime.TwoExtensions.unit
#print axioms Collatz.InverseTime.Arrives.special_prefix
#print axioms Collatz.InverseTime.companion_bits
#print axioms Collatz.InverseTime.nonspecial_bits
#print axioms Collatz.InverseTime.triple_bits
#print axioms Collatz.InverseTime.binary_delays
#print axioms Collatz.InverseTime.binary_two
#print axioms Collatz.InverseTime.paired_gaps
#print axioms Collatz.InverseTime.stays_two
#print axioms Collatz.InverseTime.stays_four
#print axioms Collatz.InverseTime.three_in_four
#print axioms Collatz.InverseTime.delayed_four
#print axioms Collatz.InverseTime.ExtendsBits.bits
#print axioms Collatz.InverseTime.Arrives.replay
#print axioms Collatz.InverseTime.record_start
#print axioms Collatz.InverseTime.record_extensions
#print axioms Collatz.InverseTime.unit_replay
#print axioms Collatz.InverseTime.record_example
#print axioms Collatz.InverseTime.no_even_winner
#print axioms Collatz.InverseTime.no_lower_record
#print axioms Collatz.InverseTime.final_rise
#print axioms Collatz.InverseTime.record_fits
#print axioms Collatz.InverseTime.first_fall_rule
#print axioms Collatz.InverseTime.record_companion
#print axioms Collatz.InverseTime.even_band
#print axioms Collatz.InverseTime.record_double
#print axioms Collatz.InverseTime.six_suffixes
#print axioms Collatz.InverseTime.all_trits
#print axioms Collatz.Multiplier.Prefer.trans
#print axioms Collatz.Multiplier.scale
#print axioms Collatz.Multiplier.Wins.trans
#print axioms Collatz.Multiplier.Wins.extend
#print axioms Collatz.Multiplier.Better.meet
#print axioms Collatz.Multiplier.Better.trans
#print axioms Collatz.Multiplier.no_self
#print axioms Collatz.Multiplier.Best.unique
#print axioms Collatz.Multiplier.Best.compare
#print axioms Collatz.Multiplier.Best.tie
#print axioms Collatz.Multiplier.Best.above_one
#print axioms Collatz.Multiplier.Best.positive
#print axioms Collatz.Multiplier.above_one_escape
#print axioms Collatz.Multiplier.Best.escapes
#print axioms Collatz.Multiplier.source_bound
#print axioms Collatz.Multiplier.rivals_bounded
#print axioms Collatz.Multiplier.finite_best
#print axioms Collatz.Multiplier.high_best
#print axioms Collatz.Multiplier.best_source
#print axioms Collatz.Multiplier.escapes_iff_best
#print axioms Collatz.Multiplier.escapes_exist_iff
#print axioms Collatz.Multiplier.profile_ge
#print axioms Collatz.Multiplier.profile_attained
#print axioms Collatz.Multiplier.Best.passes_all
#print axioms Collatz.Multiplier.passes_escape
#print axioms Collatz.Multiplier.passes_component
#print axioms Collatz.Multiplier.passes_iff
#print axioms Collatz.Multiplier.bounded_iff
#print axioms Collatz.Multiplier.next_profile
#print axioms Collatz.Multiplier.persists
#print axioms Collatz.Multiplier.passes.prefix
#print axioms Collatz.Multiplier.witness_of_loss
#print axioms Collatz.Multiplier.path_examples
#print axioms Collatz.Multiplier.block_ceiling
#print axioms Collatz.Multiplier.rival_lift
#print axioms Collatz.Multiplier.rival_down
#print axioms Collatz.Multiplier.wins_lift
#print axioms Collatz.Multiplier.loss_step
#print axioms Collatz.Multiplier.loss_shift
#print axioms Collatz.Multiplier.loss_word
#print axioms Collatz.Multiplier.rival_small
#print axioms Collatz.Multiplier.rejected_iff_loss
#print axioms Collatz.Multiplier.Loss.persist
#print axioms Collatz.Multiplier.rejected_later
#print axioms Collatz.Multiplier.Best.no_loss
#print axioms Collatz.Multiplier.test_bound
#print axioms Collatz.Multiplier.word_component
#print axioms Collatz.Multiplier.word_criterion
#print axioms Collatz.Multiplier.no_shorter
#print axioms Collatz.Multiplier.all_rises
#print axioms Collatz.Multiplier.all_ones
#print axioms Collatz.Multiplier.trim
#print axioms Collatz.Multiplier.more_rises
#print axioms Collatz.Multiplier.Strict.loss
#print axioms Collatz.Multiplier.loss_iff_deadline
#print axioms Collatz.Multiplier.loss_iff_rises
#print axioms Collatz.Multiplier.profile_next
#print axioms Collatz.Multiplier.profile_dom
#print axioms Collatz.Multiplier.strict_iff
#print axioms Collatz.Multiplier.strict_step
#print axioms Collatz.Multiplier.passes_step
#print axioms Collatz.Multiplier.passes_word
#print axioms Collatz.Multiplier.passes_of_survives
#print axioms Collatz.Multiplier.tie_counts
#print axioms Collatz.Multiplier.rejected_iff
#print axioms Collatz.Multiplier.trim_example
#print axioms Collatz.Multiplier.same_time
#print axioms Collatz.Multiplier.choose_path
#print axioms Collatz.Multiplier.choose_score
#print axioms Collatz.Multiplier.no_loss_prefix
#print axioms Collatz.Multiplier.least_start
#print axioms Collatz.Multiplier.least_time
#print axioms Collatz.Multiplier.unique_word
#print axioms Collatz.Multiplier.prefix_example
#print axioms Collatz.Multiplier.live_iff
#print axioms Collatz.Multiplier.Live.prefix
#print axioms Collatz.Multiplier.Live.bound
#print axioms Collatz.Multiplier.Live.ballot
#print axioms Collatz.Multiplier.Ballot.prefix
#print axioms Collatz.Multiplier.Ballot.bound
#print axioms Collatz.Multiplier.Live.unique
#print axioms Collatz.Multiplier.choose_word
#print axioms Collatz.Multiplier.cut_rises
#print axioms Collatz.Multiplier.given_split
#print axioms Collatz.Multiplier.selected_split
#print axioms Collatz.Multiplier.Split.tag_lt
#print axioms Collatz.Multiplier.Split.identify
#print axioms Collatz.Multiplier.one_per_height
#print axioms Collatz.Multiplier.later_rises
#print axioms Collatz.Multiplier.winner_at
#print axioms Collatz.Multiplier.short_wins
#print axioms Collatz.Multiplier.Fresh.earlier
#print axioms Collatz.Multiplier.unsnoc
#print axioms Collatz.Multiplier.last_parity
#print axioms Collatz.Multiplier.align
#print axioms Collatz.Multiplier.Ballot.correction
#print axioms Collatz.Multiplier.Outruns.score
#print axioms Collatz.Multiplier.Outruns.gap
#print axioms Collatz.Multiplier.first_pair
#print axioms Collatz.Multiplier.Encounter.tail
#print axioms Collatz.Multiplier.Encounter.affine
#print axioms Collatz.Multiplier.Encounter.divides
#print axioms Collatz.Multiplier.Encounter.separation
#print axioms Collatz.Multiplier.offset_cons
#print axioms Collatz.Multiplier.offset_even
#print axioms Collatz.Multiplier.Outruns.cap
#print axioms Collatz.Multiplier.Outruns.codes
#print axioms Collatz.Multiplier.aligned_example
#print axioms Collatz.Multiplier.mass_four
#print axioms Collatz.Multiplier.block_size
#print axioms Collatz.Multiplier.bits_bracket
#print axioms Collatz.Multiplier.winningRows_iff
#print axioms Collatz.Multiplier.four_steps
#print axioms Collatz.Multiplier.waitLoss_le
#print axioms Collatz.Multiplier.waitLoss_gt
#print axioms Collatz.Multiplier.waitLoss_fifteen
#print axioms Collatz.Multiplier.kept_le_full
#print axioms Collatz.Multiplier.powers_four
#print axioms Collatz.Multiplier.rival_in_periods
#print axioms Collatz.Multiplier.first_wins
#print axioms Collatz.Multiplier.first_unseen
#print axioms Collatz.Multiplier.first_count_le
#print axioms Collatz.Multiplier.first_counts
#print axioms Collatz.Multiplier.first_iff_winner
#print axioms Collatz.Multiplier.unseen_iff
#print axioms Collatz.Multiplier.first_profile_iff
#print axioms Collatz.Multiplier.layer_winners
#print axioms Collatz.Multiplier.winner_example
#print axioms Collatz.Multiplier.previous_lt
#print axioms Collatz.Multiplier.before_bound
#print axioms Collatz.Multiplier.before_witness
#print axioms Collatz.Multiplier.previous_step
#print axioms Collatz.Multiplier.previous_period
#print axioms Collatz.Multiplier.earlier_grid
#print axioms Collatz.Multiplier.last_copy_iff
#print axioms Collatz.Multiplier.last_copy
#print axioms Collatz.Multiplier.universal_copy
#print axioms Collatz.Multiplier.topRow_iff
#print axioms Collatz.Multiplier.topRow_bound
#print axioms Collatz.Multiplier.gap_data
#print axioms Collatz.Multiplier.covers_all
#print axioms Collatz.Multiplier.plus_one_covers
#print axioms Collatz.Multiplier.covers_nineteen
#print axioms Collatz.Multiplier.near_nineteen
#print axioms Collatz.Multiplier.wins_nineteen
#print axioms Collatz.Multiplier.sharp_nineteen
#print axioms Collatz.Multiplier.earlier_eq
#print axioms Collatz.Multiplier.earlier_lt
#print axioms Collatz.Multiplier.earlier_bound
#print axioms Collatz.Multiplier.earlier_attained
#print axioms Collatz.Multiplier.earlier_append
#print axioms Collatz.Multiplier.earlier_floor
#print axioms Collatz.Multiplier.Improved.positive
#print axioms Collatz.Multiplier.Improved.last
#print axioms Collatz.Multiplier.Improved.attained
#print axioms Collatz.Multiplier.Pursues.fewer
#print axioms Collatz.Multiplier.Pursues.close
#print axioms Collatz.Multiplier.Pursues.last
#print axioms Collatz.Multiplier.Pursues.meet
#print axioms Collatz.Multiplier.changes_example
#print axioms Collatz.Multiplier.Ballot.third
#print axioms Collatz.Multiplier.Pursues.power
#print axioms Collatz.Multiplier.Pursues.rises
#print axioms Collatz.Multiplier.Pursues.suffix
#print axioms Collatz.Multiplier.Pursues.cap
#print axioms Collatz.Multiplier.Pursues.codes
#print axioms Collatz.Multiplier.Pursues.cut
#print axioms Collatz.Multiplier.cost_step
#print axioms Collatz.Multiplier.profile_cost
#print axioms Collatz.Multiplier.predicted_of_cost
#print axioms Collatz.Multiplier.predicted_later
#print axioms Collatz.Multiplier.prediction_iff
#print axioms Collatz.Multiplier.predicted_sound
#print axioms Collatz.Multiplier.predicted_prefix
#print axioms Collatz.Multiplier.missed_sources
#print axioms Collatz.Multiplier.partial_example
#print axioms Collatz.Multiplier.due_step
#print axioms Collatz.Multiplier.due_first
#print axioms Collatz.Multiplier.missed_edge
#print axioms Collatz.Multiplier.due_disagrees
#print axioms Collatz.Multiplier.Sole.prefix
#print axioms Collatz.Multiplier.Sole.first
#print axioms Collatz.Multiplier.closed_forever
#print axioms Collatz.Multiplier.sole_before_entry
#print axioms Collatz.Multiplier.Over.later
#print axioms Collatz.Multiplier.Sole.missed
#print axioms Collatz.Multiplier.trap27_closed
#print axioms Collatz.Multiplier.last_alone
#print axioms Collatz.Multiplier.permanent_misses
#print axioms Collatz.Multiplier.missed_peak
#print axioms Collatz.Multiplier.trap27_bound
#print axioms Collatz.Multiplier.peak28
#print axioms Collatz.Multiplier.beneath_rise
#print axioms Collatz.Multiplier.beneath_fall
#print axioms Collatz.Multiplier.beyond
#print axioms Collatz.Multiplier.after_two
#print axioms Collatz.Multiplier.simple_iff
#print axioms Collatz.Multiplier.simple_edge
#print axioms Collatz.Multiplier.first_prediction
#print axioms Collatz.Multiplier.corner_rule
#print axioms Collatz.Multiplier.no_ones
#print axioms Collatz.Multiplier.simple_peak
#print axioms Collatz.Multiplier.corner_peak
#print axioms Collatz.Multiplier.least_peak
#print axioms Collatz.Multiplier.one_period
#print axioms Collatz.Multiplier.peak_prediction
#print axioms Collatz.Multiplier.record_prediction
#print axioms Collatz.Multiplier.HighRecord.predicted
#print axioms Collatz.Multiplier.HighRecord.cap
#print axioms Collatz.Multiplier.in_cut
#print axioms Collatz.Multiplier.due_length
#print axioms Collatz.Multiplier.due_winner
#print axioms Collatz.Multiplier.copy_line
#print axioms Collatz.Multiplier.Selected.due
#print axioms Collatz.Multiplier.Selected.bound
#print axioms Collatz.Multiplier.due_copies
#print axioms Collatz.Multiplier.copy_unique
#print axioms Collatz.Multiplier.two_and_half
#print axioms Collatz.Multiplier.new_squares
#print axioms Collatz.Multiplier.three_intervals
#print axioms Collatz.Multiplier.all_layers
#print axioms Collatz.Multiplier.compare_squares
#print axioms Collatz.Multiplier.two_profile_steps
#print axioms Collatz.Multiplier.small_moments
#print axioms Collatz.Multiplier.two_step_lower
#print axioms Collatz.Multiplier.Ahead.later
#print axioms Collatz.Multiplier.finite_arrivals
#print axioms Collatz.Multiplier.equal_dates
#print axioms Collatz.Multiplier.fixed_offset
#print axioms Collatz.Multiplier.has_earlier
#print axioms Collatz.Multiplier.best_before
#print axioms Collatz.Multiplier.high_after
#print axioms Collatz.Multiplier.finite_earlier_sources
#print axioms Collatz.Multiplier.earlier_ready
#print axioms Collatz.Multiplier.carry_equation
#print axioms Collatz.Multiplier.carry_previous
#print axioms Collatz.Multiplier.stable_previous
#print axioms Collatz.Multiplier.stable_ratio
#print axioms Collatz.Multiplier.bounded_correction
#print axioms Collatz.Multiplier.tiny_endpoint
#print axioms Collatz.Multiplier.grid_round
#print axioms Collatz.Multiplier.AlwaysWins.escapes
#print axioms Collatz.Multiplier.cutoff_at_winner
#print axioms Collatz.Multiplier.lost_copy
#print axioms Collatz.Multiplier.cutoff_at_loss
#print axioms Collatz.Multiplier.previous_lower
#print axioms Collatz.Multiplier.copy_cutoff
#print axioms Collatz.Multiplier.CopyCutoff.persists
#print axioms Collatz.Multiplier.fixed_last_copy
#print axioms Collatz.Multiplier.bounded_fixed_copies
#print axioms Collatz.Multiplier.fixed_component
#print axioms Collatz.Multiplier.cut_compare
#print axioms Collatz.Multiplier.CopyCutoff.unique
#print axioms Collatz.Multiplier.suffix_ceiling
#print axioms Collatz.Multiplier.FirstCopy.prefix
#print axioms Collatz.Multiplier.all_depths_copy
#print axioms Collatz.Multiplier.bounded_one_failure
#print axioms Collatz.Multiplier.win_example
#print axioms Collatz.Multiplier.copy_example
#print axioms Collatz.Multiplier.rival_cap
#print axioms Collatz.Multiplier.Screen.bounds
#print axioms Collatz.Multiplier.earlier31
#print axioms Collatz.Multiplier.arrivals_at_46
#print axioms Collatz.Multiplier.screen27
#print axioms Collatz.Multiplier.last_win27
#print axioms Collatz.Multiplier.copies_at_58
#print axioms Collatz.Multiplier.copies_at_8
#print axioms Collatz.Multiplier.copies27
#print axioms Collatz.Multiplier.simple_first
#print axioms Collatz.Multiplier.high_first
#print axioms Collatz.Multiplier.first_arc
#print axioms Collatz.Multiplier.first_profile_cost
#print axioms Collatz.Multiplier.highStart_cut
#print axioms Collatz.Multiplier.uniform_cost
#print axioms Collatz.Multiplier.AtProfile.source
#print axioms Collatz.Multiplier.AtProfile.bounded
#print axioms Collatz.Multiplier.AtProfile.small
#print axioms Collatz.Multiplier.Attains.bound
#print axioms Collatz.Multiplier.profile_winner
#print axioms Collatz.Multiplier.small_loss
#print axioms Collatz.Multiplier.smallRejected_iff
#print axioms Collatz.Multiplier.same_rejection
#print axioms Collatz.Multiplier.small_test27
#print axioms Collatz.Multiplier.small_bits
#print axioms Collatz.Multiplier.earlierTooLarge_iff
#print axioms Collatz.Multiplier.testCopy_iff
#print axioms Collatz.Multiplier.tested_copy
#print axioms Collatz.Modification.count_by_weight
