# Collatz in Lean

**The HTML book and Lean sources are authoritative.** The
[PDF](Collatz-in-Lean.pdf) is a conventional fallback for reading and
printing. The [source for the print snapshot](https://github.com/vkuncak/collatz/commit/48fa76d1bb8498f9d7a9376ba142a17b8367978b)
covers Chapters 1–90. The optional Chapter 1A is on pages 13–31.
Chapters 64–90 run from page 460 through page 556, with the
tree of winning visits on pages 552–556.
Both editions use the same source. See
[Print edition](#print-edition) below.

[Read the book online](https://vkuncak.github.io/collatz/) or open
[index.html](index.html) locally in your browser. GitHub's file
viewer displays the HTML source. Keep the HTML files together for
navigation between chapters. Reading requires neither Lean nor a network
connection. To share a copy, run `python3 -I -S scripts/render_chapters.py --zip`
from `lean/`. The optional archive at `.lake/Collatz-in-Lean.zip` contains
the HTML files and the self-contained [complex explorer](../../complex-explorer/index.html).
Extract the whole archive and open `lean/book/index.html` to keep all
relative links working. The archive stays out of version control.

## How to read it

Start with a positive integer and follow the arrows. All arithmetic
notation, the two clocks and the meaning of convergence are introduced
in Chapter 1. The [fixed-time maximum](../Collatz/FixedTime.lean) appears
there too, with a [comparison to maximum excursion](../../research_directions/word-growth-2026-12-13/LITERATURE.md).
Chapters 1–4 form a short course. [Chapter 1A](Chapter01A.html)
is an optional detour into the shortcut modulo $2^k$.
It explains why a $w$-bit numerator leaves $w-1$ bits after
halving and how $M$ predicts the first possible overflow.
Chapters 52–63 also use the machine to study digits of exact
trajectories. Throughout the book $T$ means the ordinary, exact
shortcut. We name the finite map whenever we use it.
The conjecture is open.

To follow **binary iteration and inverse visits**, start with
[the example from 13](../../guide/binary_transducers.md).
[Chapter 64](Chapter64.html) asks how much a machine must remember,
[Chapter 78](Chapter78.html) asks which inputs reach 1 by a deadline,
and [Chapter 90](Chapter90.html) relates meetings to first appearances.
The [closing assessment](../../research_report/binary_review.md)
connects these questions to earlier chapters and lists open problems.

For a short route, [take the tour](results.html), browse the
[longer selection](results.html#highlights) of general results, or
[follow 27 and 31](#one-example-three-questions). They reach
242 on different dates. Changing which of them is in the table
changes when 242 sets a record. Keeping the table fixed and
changing the deadline asks when a prediction catches up.

To follow **height and time**, start with [four three-bit numbers](Chapter01.html#module-collatz-fixedtime-878a848667),
compare [the highest and latest peaks](Chapter03.html#module-collatz-twotimes-7ee5ac005a),
and see how to [certify a record among 64-bit starts](Chapter04.html#module-collatz-sixtyfour-4591d5dd66).
For a different view, [Chapter 13](Chapter13.html) counts each number once across all paths.
[Chapter 14](Chapter14.html) returns to the upper end of the same table.
[Chapter 15](Chapter15.html) compares neighboring rows, isolated heights and differences in a single column.
[Chapter 16](Chapter16.html) counts the different heights and their multiplicities at fixed fall counts.
[Chapter 17](Chapter17.html) counts repetitions near the maximum and explains why [only six heights](results.html#r-six-exceptions) disappear on deleting half the starts.
[Chapter 18](Chapter18.html) fixes the target and number of rises, then finds all possible lengths from an odd start.
[Chapter 19](Chapter19.html) compares multipliers at a meeting and gives a criterion for escape.
[Chapter 20](Chapter20.html) counts winning words at the bias where the log multiplier has mean zero.
[Chapter 21](Chapter21.html) asks when a winning path first discovers a height in a finite table.
[Chapter 22](Chapter22.html) sums the powers of new heights at their first visit.
[Chapter 23](Chapter23.html) returns to one fixed start and gives an equivalent test for boundedness.
[Chapter 24](Chapter24.html) bounds the starting values of rivals at every deadline.
[Chapter 25](Chapter25.html) asks when the best multiplier gives the smallest possible start.
[Chapter 26](Chapter26.html) lets a smaller visitor take as much time as it wants, with a cap on odd steps.
[Chapter 27](Chapter27.html) returns to records and the error in estimating the least starting value.
[Chapter 28](Chapter28.html) explains how to test thousands of deadlines by comparing a shortest rival with a suffix.
[Chapter 29](Chapter29.html) gives an unconditional asymptotic upper bound and describes paths close to it.
[Chapter 30](Chapter30.html) bounds inverse errors for tables whose starting values grow polynomially in the deadline.
[Chapter 31](Chapter31.html) uses comparisons in both directions to ask for a positive error per step.
[Chapter 32](Chapter32.html) sums the possible failures at the first start across all odd depths, with exponential weights.
[Chapter 33](Chapter33.html) checks when the two budgets and the multiplier order agree without changing the start.
[Chapter 34](Chapter34.html) follows one hypothetical escaping component through every sufficiently large range of starts.
[Chapter 35](Chapter35.html) asks how many pairs of rows could disagree and how much earlier one would have to arrive.
[Chapter 36](Chapter36.html) compares the zeroes of the inverse error with convergence, using both height and cycle estimates.
[Chapter 37](Chapter37.html) tracks the moving target from one start and proves eventual periodicity of the errors.
[Chapter 38](Chapter38.html) follows each new discovery past its first date and gives the eventual rate of missed heights.
[Chapter 39](Chapter39.html) locates every cutoff where an escaping component would add a permanent miss per step.
[Chapter 40](Chapter40.html) compares the cost of predicting the running records with that of covering every discovery.
[Chapter 41](Chapter41.html) starts at the first possible missed record. One halving between two climbs gives as many consecutive missed records as we ask for.
[Chapter 42](Chapter42.html) finds a single possible miss and uses it to identify the least period of the all-heights test at every horizon.
[Chapter 43](Chapter43.html) uses the last exit to cut the list of extra rows and identify record misses after two falls.
[Chapter 44](Chapter44.html) uses first drops to certify convergence, the record height and every late inverse deadline for that record.
[Chapter 45](Chapter45.html) certifies two-fall records from just three dates on a short list of possible rivals.
[Chapter 46](Chapter46.html) reduces the search for later missed records to polynomially many starting rows for a fixed fall count.
[Chapter 47](Chapter47.html) uses a pair of fall positions to certify the 64-bit maximum and all table sizes with the same peak.
[Chapter 48](Chapter48.html) proves the counter range and sizes the work left by the first 64 steps.
[Chapter 49](Chapter49.html) classifies all extensions and derives a compact modular sieve.
[Chapter 50](Chapter50.html) counts first drops by modular addition on a partial period.
[Chapter 51](Chapter51.html) gives an output-sensitive search and explains the separate costs of counting and continuing the survivors.
[Chapter 52](Chapter52.html) counts the times bit 31 must be set on a hypothetical counterexample and gives a bounded first-hit search.
[Chapter 53](Chapter53.html) constructs exact lifts of finite traces, detects repetitions from one column and proves a deadline for bit 63.
[Chapter 54](Chapter54.html) charges the correction to a score on binary words and applies it to records from 64-bit starts.
[Chapter 55](Chapter55.html) removes the size threshold from the correction estimate on distinct inputs above one. The application detects every binary digit.
[Chapter 56](Chapter56.html) compares many shorter inverse paths by one lookup, with a proof for convergence and a separate application to unsigned arithmetic.
[Chapter 57](Chapter57.html) turns the termination question into a uniform inequality on two columns of exact orbits.
[Chapter 58](Chapter58.html) uses gains and first drops of exact trajectories to detect unsigned cycles.
[Chapter 59](Chapter59.html) finds twelve leading ones in the bitwise OR of fourteen consecutive exact values.
[Chapter 60](Chapter60.html) shows that twelve is the minimum separation of two fixed zero bits permitting unbounded exact gain.
[Chapter 61](Chapter61.html) classifies the word widths that admit a fixed parity pattern and constructs simultaneous zero bits on exact climbs.
[Chapter 62](Chapter62.html) finds the unique five positions that can stay clear among the low 64 bits during arbitrarily large exact gains.
[Chapter 63](Chapter63.html) classifies the first possible gap between missing positions and reduces a general list of bits to the smallest machine.
[Chapter 64](Chapter64.html) computes the exact number of states for every power of both maps on binary inputs.
[Chapter 65](Chapter65.html) finds a regular family of indices in the sufficient class whose next landing defeats finite memory.
[Chapter 66](Chapter66.html) gives an exact tradeoff between grouping steps and using more clauses in a safety proof.
[Chapter 67](Chapter67.html) classifies the smallest synchronous checker for every shortcut power.
[Chapter 68](Chapter68.html) gives the linear circuit construction and a gate lower bound for any fixed code per state.
[Chapter 69](Chapter69.html) finds the coarsest exact abstraction of a carry component for any observation.
[Chapter 70](Chapter70.html) proves when low bits decide actual descent and minimizes a family of Boolean tests.
[Chapter 71](Chapter71.html) compares squaring a streaming machine with building a circuit for a whole word.
[Chapter 72](Chapter72.html) turns escape into a question about binary prefixes and shows where regular approximations fail.
[Chapter 73](Chapter73.html) asks what it would take for a grammar or even a single counter to separate these paths.
[Chapter 74](Chapter74.html) uses the same test at two scales to control all future records of $M$.
[Chapter 75](Chapter75.html) counts successful continuations and shows exactly how much the count remembers.
[Chapter 76](Chapter76.html) gives the exact states for deciding on ordinary bits, a storage lower bound and four circuit designs.
[Chapter 77](Chapter77.html) exchanges time with rank on actual trajectories and proves the product rule for Chapter 75.
[Chapter 78](Chapter78.html) grows the two padded binary languages backwards from 1 and verifies the first missing values.
[Chapter 79](Chapter79.html) forces exponentially many states in either input direction, even allowing nondeterminism.
[Chapter 80](Chapter80.html) shows that regularity of the union is equivalent to Collatz. The proof includes the required case of Cobham's theorem.
[Chapter 81](Chapter81.html) compares finite tables with unrestricted high digits and explains which order of limits matters for convergence.
[Chapter 82](Chapter82.html) proves nonregularity of each phase, extends the rigidity theorem to any fixed block of steps and classifies arbitrary observation dates.
[Chapter 83](Chapter83.html) classifies every set of permitted first visits to 1. It proves rigidity with a finite set of exceptions.
[Chapter 84](Chapter84.html) characterizes the internal nodes of the low-first survival diagram and proves a verification rule for sets of current heights.
[Chapter 85](Chapter85.html) computes the 501-node count and bounds the diagram including inverse comparisons. It proves a sufficient check on accepted paths.
[Chapter 86](Chapter86.html) bounds the cost of listing survivors of the two meeting tests. The proof of the rate continues in Lean with Mathlib.
[Chapter 87](Chapter87.html) bounds the number of residual questions at every depth, including after hiding the additional parities.
[Chapter 88](Chapter88.html) uses the same inverse search for visits and progression certificates, including with extra steps for a smaller visitor.
[Chapter 89](Chapter89.html) bounds how many starts survive arbitrarily large finite allowances and how much further refinement can remove.
[Chapter 90](Chapter90.html) uses one tree of inverse winners for extra meeting time, counting removals and the previous multiplier of a discovery.

| Chapter | Question | A place to start in the source |
| --- | --- | --- |
| [1](Chapter01.html) | Does taking a shortcut change whether we reach 1? | [Basic](../Collatz/Basic.lean), [Trace](../Collatz/Trace.lean), [FixedTime](../Collatz/FixedTime.lean) |
| [1A](Chapter01A.html) | What if the machine overflows? | [Wrapped](../Collatz/Wrapped.lean), [WrapMod](../Collatz/WrapMod.lean), [WrapMaximum](../Collatz/WrapMaximum.lean), [WrapFamily](../Collatz/WrapFamily.lean), [WrapZero](../Collatz/WrapZero.lean), [WrapScan](../WrapScan.lean), [WrapDrop](../Collatz/WrapDrop.lean), [WrapNative](../Collatz/WrapNative.lean), [WrapWide](../Collatz/WrapWide.lean), [WrapWord](../Collatz/WrapWord.lean), [WrapBudget](../Collatz/WrapBudget.lean), [WrapCut](../Collatz/WrapCut.lean), [WrapShare](../Collatz/WrapShare.lean), [WrapSign](../Collatz/WrapSign.lean), [WrapDigit](../Collatz/WrapDigit.lean), [OverflowArc](../Collatz/OverflowArc.lean), [OverflowPiece](../Collatz/OverflowPiece.lean), [OverflowJoin](../Collatz/OverflowJoin.lean), [BandScan](../BandScan.lean), [BandLocal](../Collatz/BandLocal.lean), [BandArrow](../Collatz/BandArrow.lean), [BandKey](../Collatz/BandKey.lean), [BandWindow](../Collatz/BandWindow.lean), [BandTable](../Collatz/BandTable.lean), [BandCover](../Collatz/BandCover.lean), [BandJoin](../Collatz/BandJoin.lean), [BandBranch](../Collatz/BandBranch.lean), [BandTrace](../Collatz/BandTrace.lean), [BandRecords](../Collatz/BandRecords.lean), [BandNative](../Collatz/BandNative.lean), [BandSharp](../Collatz/BandSharp.lean), [MachineRival](../Collatz/MachineRival.lean), [MachineRaceBase](../Collatz/MachineRaceBase.lean), [MachineExtra](../Collatz/MachineExtra.lean), [BandLeast](../Collatz/BandLeast.lean), [WrapConnection](../Collatz/WrapConnection.lean) |
| [2](Chapter02.html) | Why would every nontrivial cycle visit 20 modulo 27? | [Rank](../Collatz/Rank.lean), [Return](../Collatz/Return.lean), [RationalDigits](../Collatz/RationalDigits.lean) |
| [3](Chapter03.html) | How long can a trajectory rise at the maximal rate? | [GrowthLab](../Collatz/GrowthLab.lean), [PeakTail](../Collatz/PeakTail.lean), [Coordinated](../Collatz/Coordinated.lean), [Realize](../Collatz/Realize.lean), [WordGrowth](../Collatz/WordGrowth.lean), [OneFall](../Collatz/OneFall.lean) |
| [4](Chapter04.html) | Can we certify a maximum over $2^{63}$ starts? | [SearchLab](../Collatz/SearchLab.lean), [PrefixMerge](../Collatz/PrefixMerge.lean), [BinaryRoot](../Collatz/BinaryRoot.lean), [SixtyFour](../Collatz/SixtyFour.lean) |
| [5](Chapter05.html) | How sparse can a sufficient set be? | [Sparse](../Collatz/Sparse.lean), [DigitCover](../Collatz/DigitCover.lean), [FallLengths](../Collatz/FallLengths.lean) |
| [6](Chapter06.html) | Which inputs can share a first landing? | [MinimumRules](../Collatz/MinimumRules.lean) |
| [7](Chapter07.html) | Which changes preserve the convergence question? | [Accelerate](../Collatz/Accelerate.lean), [Modification](../Collatz/Modification.lean) |
| [8](Chapter08.html) | Can the same source keep winning at every record depth? | [Record](../Collatz/Record.lean), [Competition](../Collatz/Competition.lean) |
| [9](Chapter09.html) | When can a shorter history replace a longer one? | [Optimum](../Collatz/Optimum.lean) |
| [10](Chapter10.html) | On which steps would a rank have to decrease? | [ExcursionReturn](../Collatz/ExcursionReturn.lean), [WindowRank](../Collatz/WindowRank.lean) |
| [11](Chapter11.html) | How do visits constrain cycles, high climbs and competing starts? | [LandingBalance](../Collatz/LandingBalance.lean), [LandingVisitor](../Collatz/LandingVisitor.lean), [CleanReturn](../Collatz/CleanReturn.lean), [GreedyGap](../Collatz/GreedyGap.lean) |
| [12](Chapter12.html) | How much can a smaller start catch up in a given number of extra steps? | [RiseLaw](../Collatz/RiseLaw.lean), [ReturnChain](../Collatz/ReturnChain.lean), [ReturnRatio](../Collatz/ReturnRatio.lean) |
| [13](Chapter13.html) | How many high values appear, and when? | [FirstRows](../Collatz/FirstRows.lean), [InverseProfile](../Collatz/InverseProfile.lean), [HeightTable](../Collatz/HeightTable.lean), [BestCut](../Collatz/BestCut.lean) |
| [14](Chapter14.html) | How many values lie near the maximum? | [OnePeriod](../Collatz/OnePeriod.lean), [ThreeHigh](../Collatz/ThreeHigh.lean), [HighWindow](../Collatz/HighWindow.lean), [BoundaryTime](../Collatz/BoundaryTime.lean), [HighSplit](../Collatz/HighSplit.lean), [HeightFactors](../Collatz/HeightFactors.lean), [TimeAndHeight](../Collatz/TimeAndHeight.lean), [PowerSample](../Collatz/PowerSample.lean), [PrefixOrder](../Collatz/PrefixOrder.lean), [SourceDigits](../Collatz/SourceDigits.lean), [PowerLimit](../Collatz/PowerLimit.lean) |
| [15](Chapter15.html) | How similar are neighboring trajectories? | [BalancedRows](../Collatz/BalancedRows.lean), [QuietRows](../Collatz/QuietRows.lean), [PairWeights](../Collatz/PairWeights.lean), [HeightNeighbors](../Collatz/HeightNeighbors.lean), [ReachRight](../Collatz/ReachRight.lean), [IsolatedRows](../Collatz/IsolatedRows.lean), [HeightFilters](../Collatz/HeightFilters.lean), [PeakValues](../Collatz/PeakValues.lean), [FewFalls](../Collatz/FewFalls.lean), [TwoLongRuns](../Collatz/TwoLongRuns.lean), [WidePeaks](../Collatz/WidePeaks.lean), [PadClimbs](../Collatz/PadClimbs.lean) |
| [16](Chapter16.html) | How often is a height repeated? | [FallDigits](../Collatz/FallDigits.lean), [FiberCarry](../Collatz/FiberCarry.lean), [CarryRank](../Collatz/CarryRank.lean), [LongDigit](../Collatz/LongDigit.lean), [MeetingDigits](../Collatz/MeetingDigits.lean), [PairedCarries](../Collatz/PairedCarries.lean), [LoopSpacing](../Collatz/LoopSpacing.lean), [FourFalls](../Collatz/FourFalls.lean) |
| [17](Chapter17.html) | How many high entries are repeats? | [TopFraction](../Collatz/TopFraction.lean), [ZeroDigit](../Collatz/ZeroDigit.lean), [HiddenDigits](../Collatz/HiddenDigits.lean), [BlockSources](../Collatz/BlockSources.lean), [MissingValues](../Collatz/MissingValues.lean), [ForcedEnd](../Collatz/ForcedEnd.lean), [FirstLoss](../Collatz/FirstLoss.lean) |
| [18](Chapter18.html) | Which arrival times are possible? | [InverseLengths](../Collatz/InverseLengths.lean), [FirstTime](../Collatz/FirstTime.lean), [ArrivalGaps](../Collatz/ArrivalGaps.lean), [SyracuseCost](../Collatz/SyracuseCost.lean), [ExactCosts](../Collatz/ExactCosts.lean), [LastGap](../Collatz/LastGap.lean), [FirstCompanion](../Collatz/FirstCompanion.lean), [BinaryDelays](../Collatz/BinaryDelays.lean), [DelayedRecords](../Collatz/DelayedRecords.lean), [RecordCompanion](../Collatz/RecordCompanion.lean) |
| [19](Chapter19.html) | Can one start always have the best multiplier? | [PathOrder](../Collatz/PathOrder.lean), [BestSource](../Collatz/BestSource.lean), [BestProfile](../Collatz/BestProfile.lean), [WordTest](../Collatz/WordTest.lean), [FreeTest](../Collatz/FreeTest.lean), [WordChoice](../Collatz/WordChoice.lean), [WinnerWord](../Collatz/WinnerWord.lean), [WinningColumn](../Collatz/WinningColumn.lean), [NewRival](../Collatz/NewRival.lean), [PairOffset](../Collatz/PairOffset.lean), [WinningMass](../Collatz/WinningMass.lean) |
| [20](Chapter20.html) | What happens at the threshold? | [WinningRows](../Collatz/WinningRows.lean), [WaitingRows](../Collatz/WaitingRows.lean), [PowerRows](../Collatz/PowerRows.lean) |
| [21](Chapter21.html) | When does a winning path discover its height? | [FirstWinner](../Collatz/FirstWinner.lean), [CopyGap](../Collatz/CopyGap.lean), [RisingFloor](../Collatz/RisingFloor.lean), [MarginCode](../Collatz/MarginCode.lean), [PartialPeriod](../Collatz/PartialPeriod.lean), [OnlyVisit](../Collatz/OnlyVisit.lean), [CornerRule](../Collatz/CornerRule.lean) |
| [22](Chapter22.html) | How much comes from the last column? | [DueCopies](../Collatz/DueCopies.lean), [FirstSquares](../Collatz/FirstSquares.lean), [WholeLayers](../Collatz/WholeLayers.lean), [ProfileSums](../Collatz/ProfileSums.lean), [ThreeSums](../Collatz/ThreeSums.lean) |
| [23](Chapter23.html) | Can a fixed copy keep making first appearances? | [FixedRivals](../Collatz/FixedRivals.lean), [CopyCutoff](../Collatz/CopyCutoff.lean), [CopyPrefix](../Collatz/CopyPrefix.lean), [ScreenRivals](../Collatz/ScreenRivals.lean) |
| [24](Chapter24.html) | How many rival starts must we check? | [RivalRange](../Collatz/RivalRange.lean), [SmallRivals](../Collatz/SmallRivals.lean), [TestCopies](../Collatz/TestCopies.lean), [RelativeCost](../Collatz/RelativeCost.lean), [RecoveryRows](../Collatz/RecoveryRows.lean), [ProfileCheck](../Collatz/ProfileCheck.lean) |
| [25](Chapter25.html) | When does the best multiplier find the least start? | [StrideGap](../Collatz/StrideGap.lean), [LeastShift](../Collatz/LeastShift.lean), [MissIntervals](../Collatz/MissIntervals.lean), [RowWinner](../Collatz/RowWinner.lean), [GapContest](../Collatz/GapContest.lean), [OneBinary](../Collatz/OneBinary.lean), [LaterScore](../Collatz/LaterScore.lean) |
| [26](Chapter26.html) | Can the first member of a winning class be exceptional? | [OddVisitors](../Collatz/OddVisitors.lean), [FallVisitor](../Collatz/FallVisitor.lean), [ExceptionSize](../Collatz/ExceptionSize.lean), [SyracuseMinimum](../Collatz/SyracuseMinimum.lean), [OddCylinder](../Collatz/OddCylinder.lean) |
| [27](Chapter27.html) | How wrong can the inverse estimate be? | [FallCharge](../Collatz/FallCharge.lean), [ClockError](../Collatz/ClockError.lean), [ErrorWitness](../Collatz/ErrorWitness.lean), [LastRise](../Collatz/LastRise.lean), [ErrorMaximum](../Collatz/ErrorMaximum.lean), [RowReturn](../Collatz/RowReturn.lean) |
| [28](Chapter28.html) | Testing the worst order | [ShortRival](../Collatz/ShortRival.lean), [LowStrip](../Collatz/LowStrip.lean), [CutLabels](../Collatz/CutLabels.lean), [GapStep](../Collatz/GapStep.lean), [AllCuts](../Collatz/AllCuts.lean), [BracketTime](../Collatz/BracketTime.lean), [OrderNative](../Collatz/OrderNative.lean) |
| [29](Chapter29.html) | How fast can the error grow? | [QuarterStep](../Collatz/QuarterStep.lean), [WorstRow](../Collatz/WorstRow.lean), [TightWord](../Collatz/TightWord.lean) |
| [30](Chapter30.html) | How large must the start be? | [DistinctBlocks](../Collatz/DistinctBlocks.lean), [RowMargin](../Collatz/RowMargin.lean) |
| [31](Chapter31.html) | Can large errors persist? | [BoundedCredit](../Collatz/BoundedCredit.lean), [AgreedBlock](../Collatz/AgreedBlock.lean), [RunOffsets](../Collatz/RunOffsets.lean), [ManyMisses](../Collatz/ManyMisses.lean), [ClosedWinner](../Collatz/ClosedWinner.lean) |
| [32](Chapter32.html) | Adding the possible exceptions | [VisitorGap](../Collatz/VisitorGap.lean), [FallDuration](../Collatz/FallDuration.lean) |
| [33](Chapter33.html) | When do three tests agree? | [LocalVisitors](../Collatz/LocalVisitors.lean), [TwoPowers](../Collatz/TwoPowers.lean), [VisitorScan](../Collatz/VisitorScan.lean), [VisitorNative](../Collatz/VisitorNative.lean), [SameSource](../Collatz/SameSource.lean), [PeriodLink](../Collatz/PeriodLink.lean), [WholePeriod](../Collatz/WholePeriod.lean) |
| [34](Chapter34.html) | One escaping component in every large band | [VisitWindow](../Collatz/VisitWindow.lean), [WindowTest](../Collatz/WindowTest.lean), [WindowHeights](../Collatz/WindowHeights.lean), [WindowPair](../Collatz/WindowPair.lean), [WindowCount](../Collatz/WindowCount.lean) |
| [35](Chapter35.html) | Agreement or many reversals | [CloseLead](../Collatz/CloseLead.lean), [PairedRows](../Collatz/PairedRows.lean), [SlidingEdge](../Collatz/SlidingEdge.lean), [SharedDates](../Collatz/SharedDates.lean) |
| [36](Chapter36.html) | Can an exact inverse detect convergence? | [RoundingRoom](../Collatz/RoundingRoom.lean), [ExactHeights](../Collatz/ExactHeights.lean), [ExactTail](../Collatz/ExactTail.lean), [ExactBlocks](../Collatz/ExactBlocks.lean), [RowBudget](../Collatz/RowBudget.lean), [MovingRow](../Collatz/MovingRow.lean) |
| [37](Chapter37.html) | Must the inverse error eventually repeat? | [ReadyRows](../Collatz/ReadyRows.lean), [SteadyEstimate](../Collatz/SteadyEstimate.lean), [FixedTarget](../Collatz/FixedTarget.lean), [DiscoveryErrors](../Collatz/DiscoveryErrors.lean) |
| [38](Chapter38.html) | A fixed delay or a permanent miss? | [DatedPrediction](../Collatz/DatedPrediction.lean), [MissSchedule](../Collatz/MissSchedule.lean), [ThreeLater](../Collatz/ThreeLater.lean), [MissGrowth](../Collatz/MissGrowth.lean), [TwoTables](../Collatz/TwoTables.lean) |
| [39](Chapter39.html) | Two thresholds for each escaping component | [ComponentCost](../Collatz/ComponentCost.lean), [EntryCutoffs](../Collatz/EntryCutoffs.lean), [GlobalCutoff](../Collatz/GlobalCutoff.lean), [RecordMisses](../Collatz/RecordMisses.lean), [LargerTables](../Collatz/LargerTables.lean), [PeakCertificate](../Collatz/PeakCertificate.lean) |
| [40](Chapter40.html) | Can all the records be right while many heights are missed? | [CompleteClimbs](../Collatz/CompleteClimbs.lean), [ExtraRows](../Collatz/ExtraRows.lean), [CutoffPeriod](../Collatz/CutoffPeriod.lean), [LeastCostPeriod](../Collatz/LeastCostPeriod.lean), [CostLevels](../Collatz/CostLevels.lean), [CostNative](../Collatz/CostNative.lean) |
| [41](Chapter41.html) | Can the estimate miss record after record? | [OneFallEstimate](../Collatz/OneFallEstimate.lean), [SingleVisit](../Collatz/SingleVisit.lean), [RecordEdge](../Collatz/RecordEdge.lean), [FirstRun](../Collatz/FirstRun.lean), [RunFrequency](../Collatz/RunFrequency.lean), [RunWindow](../Collatz/RunWindow.lean), [RunSearch](../Collatz/RunSearch.lean) |
| [42](Chapter42.html) | How large a period does one yes or no answer need? | [LastThree](../Collatz/LastThree.lean), [SingleCutoff](../Collatz/SingleCutoff.lean), [EveryPeriod](../Collatz/EveryPeriod.lean) |
| [43](Chapter43.html) | Which rows can rescue a missed height? | [OutsideCost](../Collatz/OutsideCost.lean), [LastExit](../Collatz/LastExit.lean), [SparseRepair](../Collatz/SparseRepair.lean), [ShortWinner](../Collatz/ShortWinner.lean), [FewRecords](../Collatz/FewRecords.lean) |
| [44](Chapter44.html) | How a first drop certifies an all-time record | [DropClock](../Collatz/DropClock.lean), [PrefixScan](../PrefixScan.lean), [DropBlocks](../Collatz/DropBlocks.lean), [DropTree](../Collatz/DropTree.lean), [DropPeak](../Collatz/DropPeak.lean), [DropWitness](../Collatz/DropWitness.lean), [DropInverse](../Collatz/DropInverse.lean), [DropTable](../Collatz/DropTable.lean), [DropOrdinary](../Collatz/DropOrdinary.lean), [DropNative](../Collatz/DropNative.lean) |
| [45](Chapter45.html) | When can a missed record keep rising? | [OddRecord](../Collatz/OddRecord.lean), [RecordRun](../Collatz/RecordRun.lean), [TwoWait](../Collatz/TwoWait.lean), [ThreeDates](../Collatz/ThreeDates.lean), [SecondTest](../Collatz/SecondTest.lean) |
| [46](Chapter46.html) | How many columns can a rival give up? | [FallLag](../Collatz/FallLag.lean), [RecordRivals](../Collatz/RecordRivals.lean), [RecordWindow](../Collatz/RecordWindow.lean), [RivalRows](../Collatz/RivalRows.lean), [RecordSearch](../Collatz/RecordSearch.lean), [RecordExamples](../Collatz/RecordExamples.lean) |
| [47](Chapter47.html) | A kernel proof of the 64-bit peak | [FallSum](../Collatz/FallSum.lean), [ResiduePairs](../Collatz/ResiduePairs.lean), [TwoFallCover](../Collatz/TwoFallCover.lean), [PeakInterval](../Collatz/PeakInterval.lean), [Peak64](../Collatz/Peak64.lean), [Inverse64](../Collatz/Inverse64.lean) |
| [48](Chapter48.html) | How far can one counter predict first drops? | [Timely](../Collatz/Timely.lean), [CutTree](../Collatz/CutTree.lean), [CheckCut](../Collatz/CheckCut.lean), [WaitCount](../Collatz/WaitCount.lean), [SharpFarey](../Collatz/SharpFarey.lean), [ShortRange](../Collatz/ShortRange.lean), [ExtendCounts](../Collatz/ExtendCounts.lean), [SharpCounter](../Collatz/SharpCounter.lean), [LongRange](../Collatz/LongRange.lean) |
| [49](Chapter49.html) | Screening whole groups by modular arithmetic | [DropClasses](../Collatz/DropClasses.lean), [DropDates](../Collatz/DropDates.lean), [Forced64](../Collatz/Forced64.lean), [ModScreen](../Collatz/ModScreen.lean), [SplitScreen](../Collatz/SplitScreen.lean), [ScreenDeadline](../Collatz/ScreenDeadline.lean) |
| [50](Chapter50.html) | Counting first drops beyond one period | [WordAddress](../Collatz/WordAddress.lean), [PieceSum](../Collatz/PieceSum.lean), [WordBarrier](../Collatz/WordBarrier.lean), [CountWindow](../Collatz/CountWindow.lean), [WordGroups](../Collatz/WordGroups.lean), [PairAddress](../Collatz/PairAddress.lean), [CountDates](../Collatz/CountDates.lean), [CountDeadline](../Collatz/CountDeadline.lean) |
| [51](Chapter51.html) | How much work does a verification need? | [ScreenCover](../Collatz/ScreenCover.lean), [ReplayList](../Collatz/ReplayList.lean), [HalfInput](../Collatz/HalfInput.lean), [ExactWindow](../Collatz/ExactWindow.lean), [SmallCorrection](../Collatz/SmallCorrection.lean), [PieceCost](../Collatz/PieceCost.lean), [CostCuts](../Collatz/CostCuts.lean), [CostPool](../Collatz/CostPool.lean), [WindowSpace](../Collatz/WindowSpace.lean), [OuterPiece](../Collatz/OuterPiece.lean), [MeetOutput](../Collatz/MeetOutput.lean) |
| [52](Chapter52.html) | How often must a particular bit be set? | [DigitLedger](../Collatz/DigitLedger.lean), [DigitCharge](../Collatz/DigitCharge.lean), [DigitGain](../Collatz/DigitGain.lean), [DigitDensity](../Collatz/DigitDensity.lean), [DigitGate](../Collatz/DigitGate.lean), [DigitScan](../DigitScan.lean), [DigitTests](../Collatz/DigitTests.lean), [DigitCap](../Collatz/DigitCap.lean), [DigitNative](../Collatz/DigitNative.lean) |
| [53](Chapter53.html) | What can one binary digit reveal? | [DigitReading](../Collatz/DigitReading.lean), [DigitShadow](../Collatz/DigitShadow.lean), [DigitStream](../Collatz/DigitStream.lean), [BandClass](../Collatz/BandClass.lean), [BandExactScan](../BandExactScan.lean), [BandStay](../Collatz/BandStay.lean), [BandExactNative](../Collatz/BandExactNative.lean), [BandExact](../Collatz/BandExact.lean), [DigitCycle](../Collatz/DigitCycle.lean), [DigitSpan](../Collatz/DigitSpan.lean), [DigitTrace](../Collatz/DigitTrace.lean), [DigitExamples](../Collatz/DigitExamples.lean), [OverflowSign](../Collatz/OverflowSign.lean), [OverflowBits](../Collatz/OverflowBits.lean) |
| [54](Chapter54.html) | How much can the added ones change a path? | [ScorePrefix](../Collatz/ScorePrefix.lean), [ScoreTree](../Collatz/ScoreTree.lean), [ScoreClocks](../Collatz/ScoreClocks.lean), [ScoreSource](../Collatz/ScoreSource.lean) |
| [55](Chapter55.html) | From the error before one to every binary digit | [ResidueDrop](../Collatz/ResidueDrop.lean), [ResidueScan](../ResidueScan.lean), [ResidueBase](../Collatz/ResidueBase.lean), [ResidueNative](../Collatz/ResidueNative.lean), [ResidueConsequences](../Collatz/ResidueConsequences.lean) |
| [56](Chapter56.html) | Testing many paths to the same destination | [InverseTable](../Collatz/InverseTable.lean), [InverseReal](../Collatz/InverseReal.lean), [InversePass](../Collatz/InversePass.lean), [InverseMask](../Collatz/InverseMask.lean), [InverseCertificate](../Collatz/InverseCertificate.lean), [InverseExample](../Collatz/InverseExample.lean) |
| [57](Chapter57.html) | Can two bits decide unsigned termination? | [ExactCharges](../Collatz/ExactCharges.lean), [StoppedScore](../Collatz/StoppedScore.lean), [LeastScore](../Collatz/LeastScore.lean), [ScoreBridge](../Collatz/ScoreBridge.lean), [ExactCharges32](../Collatz/ExactCharges32.lean), [ExactCharges64](../Collatz/ExactCharges64.lean) |
| [58](Chapter58.html) | How high can an orbit go while one bit stays clear? | [QuietBound](../Collatz/QuietBound.lean), [QuietPeak](../Collatz/QuietPeak.lean), [QuietRise](../Collatz/QuietRise.lean), [QuietPower](../Collatz/QuietPower.lean), [QuietCriterion](../Collatz/QuietCriterion.lean), [QuietStops](../Collatz/QuietStops.lean), [QuietDrop](../Collatz/QuietDrop.lean), [QuietTest](../Collatz/QuietTest.lean) |
| [59](Chapter59.html) | Fourteen values cover twelve leading positions | [BitRows](../Collatz/BitRows.lean), [BitViews](../Collatz/BitViews.lean), [TopGrid](../Collatz/TopGrid.lean), [TopTest](../Collatz/TopTest.lean), [TopTwelve](../Collatz/TopTwelve.lean) |
| [60](Chapter60.html) | Two missing bits and a threshold for growth | [GapGraph](../Collatz/GapGraph.lean), [GapWindow](../Collatz/GapWindow.lean), [GapOdd](../Collatz/GapOdd.lean), [GapSmall](../Collatz/GapSmall.lean), [GapSolid](../Collatz/GapSolid.lean), [GapTest](../Collatz/GapTest.lean), [GapPhase](../Collatz/GapPhase.lean), [GapTime](../Collatz/GapTime.lean), [GapSix](../Collatz/GapSix.lean), [GapMiddle](../Collatz/GapMiddle.lean), [GapSixBound](../Collatz/GapSixBound.lean), [GapNearby](../Collatz/GapNearby.lean), [GapExample](../Collatz/GapExample.lean), [GapGain](../Collatz/GapGain.lean) |
| [61](Chapter61.html) | Which word widths admit a given loop? | [WidthDigits](../Collatz/WidthDigits.lean), [WidthPeriod](../Collatz/WidthPeriod.lean), [WidthCongruence](../Collatz/WidthCongruence.lean), [WidthStep](../Collatz/WidthStep.lean), [WidthLaps](../Collatz/WidthLaps.lean), [WidthTable](../Collatz/WidthTable.lean), [WidthSeven](../Collatz/WidthSeven.lean), [WidthExact](../Collatz/WidthExact.lean), [WidthMany](../Collatz/WidthMany.lean), [WidthCompare](../Collatz/WidthCompare.lean) |
| [62](Chapter62.html) | How many of the low 64 bits can stay zero? | [FiveTraces](../Collatz/FiveTraces.lean), [FiveSearch](../Collatz/FiveSearch.lean), [FiveTest](../Collatz/FiveTest.lean), [FiveBound](../Collatz/FiveBound.lean), [FiveColumns](../Collatz/FiveColumns.lean), [FiveSharp](../Collatz/FiveSharp.lean), [FiveBefore](../Collatz/FiveBefore.lean), [LapProjection](../Collatz/LapProjection.lean), [LapTimes](../Collatz/LapTimes.lean), [LapColumns](../Collatz/LapColumns.lean), [FiveIllustration](../Collatz/FiveIllustration.lean) |
| [63](Chapter63.html) | Which bits can stay zero as the gain grows? | [TwelveRows](../Collatz/TwelveRows.lean), [TwelveTest](../Collatz/TwelveTest.lean), [TwelvePath](../Collatz/TwelvePath.lean), [TwelveTrace](../Collatz/TwelveTrace.lean), [TwelveEquality](../Collatz/TwelveEquality.lean), [TwelveTransfer](../Collatz/TwelveTransfer.lean), [TwelveSupport](../Collatz/TwelveSupport.lean), [TwelveRise](../Collatz/TwelveRise.lean), [TwelveCopy](../Collatz/TwelveCopy.lean), [TwelveMask](../Collatz/TwelveMask.lean), [TwelveHeight](../Collatz/TwelveHeight.lean), [TwelveRank](../Collatz/TwelveRank.lean) |
| [64](Chapter64.html) | How many states compute a Collatz iterate? | [StreamStep](../Collatz/StreamStep.lean), [StreamRun](../Collatz/StreamRun.lean), [StreamSlope](../Collatz/StreamSlope.lean), [StreamUnique](../Collatz/StreamUnique.lean), [StreamStates](../Collatz/StreamStates.lean), [StreamList](../Collatz/StreamList.lean), [StreamCarry](../Collatz/StreamCarry.lean), [StreamSize](../Collatz/StreamSize.lean), [StreamMinimum](../Collatz/StreamMinimum.lean) |
| [65](Chapter65.html) | Can a finite machine compute one landing? | [StreamLanding](../Collatz/StreamLanding.lean), [StreamLength](../Collatz/StreamLength.lean), [StreamObserver](../Collatz/StreamObserver.lean), [StreamScales](../Collatz/StreamScales.lean), [StreamCut](../Collatz/StreamCut.lean) |
| [66](Chapter66.html) | How many clauses does a shortcut save? | [StreamClause](../Collatz/StreamClause.lean), [StreamAncestors](../Collatz/StreamAncestors.lean), [StreamInvariant](../Collatz/StreamInvariant.lean) |
| [67](Chapter67.html) | Why can checking an answer cost more than writing it? | [StreamPairs](../Collatz/StreamPairs.lean), [StreamExtremes](../Collatz/StreamExtremes.lean), [StreamIdentify](../Collatz/StreamIdentify.lean), [StreamWindows](../Collatz/StreamWindows.lean), [StreamPairList](../Collatz/StreamPairList.lean), [StreamPairCover](../Collatz/StreamPairCover.lean), [StreamPairSize](../Collatz/StreamPairSize.lean) |
| [68](Chapter68.html) | How much logic does a transition need? | [StreamCircuit](../Collatz/StreamCircuit.lean), [StreamGates](../Collatz/StreamGates.lean), [StreamBlocks](../Collatz/StreamBlocks.lean), [StreamClock](../Collatz/StreamClock.lean) |
| [69](Chapter69.html) | Which questions survive abstraction? | [StreamThreshold](../Collatz/StreamThreshold.lean), [StreamRotation](../Collatz/StreamRotation.lean), [StreamQuotient](../Collatz/StreamQuotient.lean), [StreamLevels](../Collatz/StreamLevels.lean) |
| [70](Chapter70.html) | Deciding descent from the low bits | [StreamBand](../Collatz/StreamBand.lean), [StreamForce](../Collatz/StreamForce.lean), [StreamPeriod](../Collatz/StreamPeriod.lean), [StreamBandTest](../Collatz/StreamBandTest.lean), [StreamDescent](../Collatz/StreamDescent.lean), [StreamWidth](../Collatz/StreamWidth.lean) |
| [71](Chapter71.html) | Squaring a Collatz circuit | [StreamFusion](../Collatz/StreamFusion.lean), [StreamBatch](../Collatz/StreamBatch.lean), [StreamDelay](../Collatz/StreamDelay.lean), [StreamSquaring](../Collatz/StreamSquaring.lean), [StreamSensitive](../Collatz/StreamSensitive.lean) |
| [72](Chapter72.html) | Can one finite machine rule out escape? | [StreamProgression](../Collatz/StreamProgression.lean), [StreamPostpone](../Collatz/StreamPostpone.lean), [StreamCover](../Collatz/StreamCover.lean), [StreamRegular](../Collatz/StreamRegular.lean), [StreamMistakes](../Collatz/StreamMistakes.lean), [StreamEscape](../Collatz/StreamEscape.lean), [StreamPadding](../Collatz/StreamPadding.lean), [StreamFalsePath](../Collatz/StreamFalsePath.lean) |
| [73](Chapter73.html) | How much would one stack buy? | [StreamSeparator](../Collatz/StreamSeparator.lean), [StreamGrammar](../Collatz/StreamGrammar.lean), [StreamPump](../Collatz/StreamPump.lean), [StreamPumpBound](../Collatz/StreamPumpBound.lean), [StreamStack](../Collatz/StreamStack.lean), [StreamSeparation](../Collatz/StreamSeparation.lean) |
| [74](Chapter74.html) | A smaller test for a late peak | [StreamOvershoot](../Collatz/StreamOvershoot.lean), [StreamRestart](../Collatz/StreamRestart.lean), [StreamPeakBound](../Collatz/StreamPeakBound.lean), [StreamPeakScale](../Collatz/StreamPeakScale.lean), [StreamBandExit](../Collatz/StreamBandExit.lean), [StreamSettle](../Collatz/StreamSettle.lean), [StreamSmall](../Collatz/StreamSmall.lean) |
| [75](Chapter75.html) | What can a count remember? | [StreamSurvival](../Collatz/StreamSurvival.lean), [StreamMass](../Collatz/StreamMass.lean), [StreamProfile](../Collatz/StreamProfile.lean), [StreamLevel](../Collatz/StreamLevel.lean), [StreamParityState](../Collatz/StreamParityState.lean), [StreamStairs](../Collatz/StreamStairs.lean) |
| [76](Chapter76.html) | How much storage does one survival bit require? | [StreamLastDate](../Collatz/StreamLastDate.lean), [StreamFlip](../Collatz/StreamFlip.lean), [StreamDigits](../Collatz/StreamDigits.lean), [StreamDecision](../Collatz/StreamDecision.lean), [StreamPrice](../Collatz/StreamPrice.lean), [StreamPrices](../Collatz/StreamPrices.lean), [StreamCounter](../Collatz/StreamCounter.lean), [StreamApply](../Collatz/StreamApply.lean), [StreamTags](../Collatz/StreamTags.lean), [StreamSlots](../Collatz/StreamSlots.lean), [StreamStorage](../Collatz/StreamStorage.lean), [StreamWires](../Collatz/StreamWires.lean), [StreamNormalize](../Collatz/StreamNormalize.lean), [StreamHalves](../Collatz/StreamHalves.lean) |
| [77](Chapter77.html) | When does a height occupy a given rank? | [StreamSign](../Collatz/StreamSign.lean), [StreamMerge](../Collatz/StreamMerge.lean), [StreamExchange](../Collatz/StreamExchange.lean), [StreamOrder](../Collatz/StreamOrder.lean), [StreamRank](../Collatz/StreamRank.lean), [StreamPartner](../Collatz/StreamPartner.lean), [StreamSymmetry](../Collatz/StreamSymmetry.lean), [StreamStride](../Collatz/StreamStride.lean), [StreamMinimumWord](../Collatz/StreamMinimumWord.lean), [StreamFactor](../Collatz/StreamFactor.lean), [StreamJump](../Collatz/StreamJump.lean), [StreamCountWords](../Collatz/StreamCountWords.lean) |
| [78](Chapter78.html) | Which binary words can we reach backwards from 1? | [StreamBasin](../Collatz/StreamBasin.lean), [StreamPadded](../Collatz/StreamPadded.lean), [StreamLanguages](../Collatz/StreamLanguages.lean), [StreamPreimage](../Collatz/StreamPreimage.lean), [StreamTrim](../Collatz/StreamTrim.lean), [StreamFirstGap](../Collatz/StreamFirstGap.lean) |
| [79](Chapter79.html) | Why must the backwards graphs grow exponentially? | [StreamColumns](../Collatz/StreamColumns.lean), [StreamBasinWidth](../Collatz/StreamBasinWidth.lean), [StreamBranches](../Collatz/StreamBranches.lean), [StreamIsolation](../Collatz/StreamIsolation.lean), [StreamCross](../Collatz/StreamCross.lean), [StreamCoverCut](../Collatz/StreamCoverCut.lean), [StreamNFA](../Collatz/StreamNFA.lean), [StreamExponential](../Collatz/StreamExponential.lean) |
| [80](Chapter80.html) | Is the union regular? | [StreamKernels](../Collatz/StreamKernels.lean), [StreamNearPowers](../Collatz/StreamNearPowers.lean), [StreamColors](../Collatz/StreamColors.lean), [StreamRecurrent](../Collatz/StreamRecurrent.lean), [StreamLocalPeriod](../Collatz/StreamLocalPeriod.lean), [StreamCobham](../Collatz/StreamCobham.lean), [StreamBreakPeriod](../Collatz/StreamBreakPeriod.lean), [StreamConstant](../Collatz/StreamConstant.lean), [StreamRigidity](../Collatz/StreamRigidity.lean) |
| [81](Chapter81.html) | Two orders of limits | [StreamPlateau](../Collatz/StreamPlateau.lean), [StreamWindowLimit](../Collatz/StreamWindowLimit.lean), [StreamSmallTables](../Collatz/StreamSmallTables.lean), [StreamTargetPower](../Collatz/StreamTargetPower.lean), [StreamDistinguish](../Collatz/StreamDistinguish.lean), [StreamFullCut](../Collatz/StreamFullCut.lean), [StreamCutSize](../Collatz/StreamCutSize.lean) |
| [82](Chapter82.html) | The parity of the arrival time | [StreamFixedSteps](../Collatz/StreamFixedSteps.lean), [StreamStridePeriod](../Collatz/StreamStridePeriod.lean), [StreamDoubleQuestion](../Collatz/StreamDoubleQuestion.lean), [StreamStrideConstant](../Collatz/StreamStrideConstant.lean), [StreamStrideRigidity](../Collatz/StreamStrideRigidity.lean), [StreamPhase](../Collatz/StreamPhase.lean), [StreamFiniteChange](../Collatz/StreamFiniteChange.lean), [StreamDates](../Collatz/StreamDates.lean), [StreamPhaseRows](../Collatz/StreamPhaseRows.lean) |
| [83](Chapter83.html) | Which first visits can a machine recognize? | [StreamTailStep](../Collatz/StreamTailStep.lean), [StreamAffineTest](../Collatz/StreamAffineTest.lean), [StreamTailPeriod](../Collatz/StreamTailPeriod.lean), [StreamTailRigid](../Collatz/StreamTailRigid.lean), [StreamFirstVisit](../Collatz/StreamFirstVisit.lean), [StreamFirstSchedule](../Collatz/StreamFirstSchedule.lean), [StreamFirstClass](../Collatz/StreamFirstClass.lean), [StreamSquareDates](../Collatz/StreamSquareDates.lean) |
| [84](Chapter84.html) | Decision diagrams for unresolved starts | [StreamNode](../Collatz/StreamNode.lean), [StreamRobdd](../Collatz/StreamRobdd.lean), [StreamImages](../Collatz/StreamImages.lean), [StreamOrders](../Collatz/StreamOrders.lean) |
| [85](Chapter85.html) | Decision diagrams on orbit parities | [StreamTrit](../Collatz/StreamTrit.lean), [StreamSieve](../Collatz/StreamSieve.lean), [StreamParityBox](../Collatz/StreamParityBox.lean), [StreamParityNodes](../Collatz/StreamParityNodes.lean), [StreamParityLimits](../Collatz/StreamParityLimits.lean), [StreamParityCount](../Collatz/StreamParityCount.lean) |
| [86](Chapter86.html) | How many starts escape every smaller visitor? | [StreamSolo](../Collatz/StreamSolo.lean), [StreamUniversal](../Collatz/StreamUniversal.lean), [StreamSoloClock](../Collatz/StreamSoloClock.lean), [StreamSoloGrowth](../Collatz/StreamSoloGrowth.lean), [StreamSoloSize](../Collatz/StreamSoloSize.lean) |
| [87](Chapter87.html) | Decision diagrams beyond the input width | [StreamEvents](../Collatz/StreamEvents.lean), [StreamSectors](../Collatz/StreamSectors.lean), [StreamRectangle](../Collatz/StreamRectangle.lean), [StreamRowCount](../Collatz/StreamRowCount.lean), [StreamCauchy](../Collatz/StreamCauchy.lean), [StreamLayer](../Collatz/StreamLayer.lean), [StreamProjection](../Collatz/StreamProjection.lean), [StreamOffsets](../Collatz/StreamOffsets.lean) |
| [88](Chapter88.html) | One search for a whole progression | [StreamAllowance](../Collatz/StreamAllowance.lean), [StreamTritCredit](../Collatz/StreamTritCredit.lean), [StreamCreditGap](../Collatz/StreamCreditGap.lean), [StreamTicket](../Collatz/StreamTicket.lean), [StreamIssue](../Collatz/StreamIssue.lean), [StreamNoTicket](../Collatz/StreamNoTicket.lean), [StreamCreditTest](../Collatz/StreamCreditTest.lean), [StreamSix](../Collatz/StreamSix.lean), [StreamInspect](../Collatz/StreamInspect.lean), [StreamCompile](../Collatz/StreamCompile.lean) |
| [89](Chapter89.html) | How many starts survive extra time? | [StreamBudgetChoice](../Collatz/StreamBudgetChoice.lean), [StreamResizing](../Collatz/StreamResizing.lean), [StreamDigitsBudget](../Collatz/StreamDigitsBudget.lean), [StreamCreditRate](../Collatz/StreamCreditRate.lean), [StreamLastRise](../Collatz/StreamLastRise.lean) |
| [90](Chapter90.html) | One ternary tree for winning visits | [StreamCalendar](../Collatz/StreamCalendar.lean), [StreamOccupancy](../Collatz/StreamOccupancy.lean), [StreamNewDigit](../Collatz/StreamNewDigit.lean), [StreamExtraFalls](../Collatz/StreamExtraFalls.lean), [StreamTritVisit](../Collatz/StreamTritVisit.lean), [StreamTritLookup](../Collatz/StreamTritLookup.lean), [StreamPredecessor](../Collatz/StreamPredecessor.lean), [StreamRecordGap](../Collatz/StreamRecordGap.lean), [StreamNotice](../Collatz/StreamNotice.lean), [StreamEdgeProfile](../Collatz/StreamEdgeProfile.lean), [StreamRecordCount](../Collatz/StreamRecordCount.lean) |

### Reading path for machine arithmetic

Compare [the two orders of division and reduction](results.html#r-wrap-reduced)
before choosing the width. With a 64-bit numerator the reduced
map keeps 63 bits. Its [zero count](results.html#r-wrap-positive)
depends on which inputs we allow. For a quick route back to
ordinary integers, follow [the first overflow](results.html#r-wrap-board)
from 40-bit starts and [the cycle from 47](results.html#r-wrap-exact).
The latter leads to [Chapter 63](Chapter63.html), which tests
for large exact gains with several prescribed zero bits.
In the other direction, [the cycle from 703](results.html#r-wrap-section)
shows why the search for 20 modulo 27 needs exact arithmetic.

### Reading path for cycle bounds

Start with [ordinary and shortcut steps](results.html#r-step-counts).
If a shortcut lap has $P$ steps and $O$ odd inputs, the same lap
takes $P+O$ ordinary steps. Write $J$ for the number of visits to
$20\bmod27$ during that lap. The [first-return map](results.html#r-landing)
takes just $J$ steps.

| Question | Where to look |
| --- | --- |
| Why must $J$ be positive? | [Forced visits](results.html#r-first-hit) and [return loops](results.html#r-jump-loop) |
| How large must $J$ be using only local checks? | [17 in the kernel, 23 with the tree check, 33 with the interval check](results.html#r-local-periods) |
| What changes with a larger verified interval? | [90, 96 and 98](results.html#r-lap-length) and [the external calculations](statements.html#note-N96) |
| How can large $P$ and small $J$ conflict? | [The correction per visit](results.html#r-sharp-correction), [the ordered sum](results.html#r-cut-sum) and [the logarithm estimate](results.html#r-period-log) |
| What would a short cycle look like? | [Many visits](results.html#r-short-lap), [few possible count pairs](results.html#r-cycle-pairs) and [many small odd values](results.html#r-short-values) |
| What does the argument tell us about the first failure of convergence? | [Bounds for particular progressions](results.html#r-minimum-starts) and [the distinction between the two minima](../../guide/cycle_bound.md) |

### Reading path for growth and competing starts

Start at [§1.3](Chapter01.html#module-collatz-fixedtime-878a848667)
for the definition of $M(k,t)$. [§§3.6–9](Chapter03.html#module-collatz-coordinated-fa5b662ee2)
ask how a word of rises and falls produces a high endpoint.
Then compare the [maximum after a fixed number of falls](results.html#r-fall-clock)
with the [last two possible times](results.html#r-two-times) and the
[earliest time to a target height](results.html#r-first-height).
For the long run there are separate time tests for
[reaching one](results.html#r-clock-finish), [repetition](results.html#r-weak-residue)
and [escape](results.html#r-clock-limits). [The limiting rate](results.html#r-clock-lap)
comes from an accessible lap when the band is bounded.
For one trajectory, see the [peak cost](results.html#r-peak-loss),
the [three times](results.html#r-peak-position) and the
[words attaining equality](results.html#r-one-climb).
The [integer counter](results.html#r-integer-score) selects one
candidate per row per block and leads to a [first-drop comparison](results.html#r-first-coefficient).
See the [uniform rule](results.html#r-uniform-counter) for the native
check and what changes with an external delay input.
[The two signs](results.html#r-dyadic-pair) and
[the prefix tests](results.html#r-record-filter) select starts.
Follow [the resulting list](results.html#r-record-tree) to a
[64-bit maximum](results.html#r-maximum-64) with an isolated native check.
Then see [the new kernel proof](Chapter47.html), which determines
every table size with the same peak.
The [landing maximum](results.html#r-two-landings) uses the bit length
of an index and measures a different set of endpoints.

### Reading path for the distribution of heights

Start with [eight rows](Chapter13.html#module-collatz-newstates-039db07541).
Count [new states](results.html#r-new-states) to measure the whole
set visited by a band. Compare [height](results.html#r-volume-height),
[clocks](results.html#r-same-rate) and [indices](results.html#r-index-rate).
The [inverse profile](results.html#r-inverse-profile) counts
reachable destinations exactly at aligned cutoffs. A
[common limit](results.html#r-volume-limit) describes the
distribution of their heights for growing time windows.
See how a [ternary tree](results.html#r-profile-twelve) and
[the two inverse branches](results.html#r-profile-excess)
bound the limiting count per start between $3/2$ and 2.
[Two tails](results.html#r-two-tails) share a coefficient thanks
to a [general limit criterion](results.html#r-two-shifts).
[Counting disjoint classes](results.html#r-positive-tail) proves
that the coefficient is positive. See [the time scale](results.html#r-depth-rate)
and [the transition](results.html#r-depth-normal) for a growing height.
The [worked example](Chapter13.html#module-collatz-heighttable-d8daacccf7)
explains the two powers of height using just two steps. [An integer family](results.html#r-table-center)
shows how [the finite comparison](results.html#r-table-error)
transfers the profile to an actual table. [HeightShare](../Collatz/HeightShare.lean)
uses that comparison to [split the sum in half](results.html#r-half-height)
by keeping almost all the different numbers in the list. The next
lesson puts [a time on each entry](results.html#r-own-height) and
uses a different cut for each new column. Their combination
leads to [four equal shares](results.html#r-quarters) and a
[comparison of prediction rules](results.html#r-predict).
[BestCut](../Collatz/BestCut.lean) asks how much one can save
by choosing the cheaper answer in every column. The [exact limit](results.html#r-prediction-size)
also explains [the mean above the central height](results.html#r-center-height).

For the opposite end of the distribution start with [the top three](results.html#r-top-three).
Lowering the threshold opens a [window at the end](results.html#r-high-window).
[A ballot count](results.html#r-band-count) certifies many different
entries in this window. A [matching upper bound](results.html#r-high-count)
also shows that [most of them arrive very late](results.html#r-last-columns).

At the center compare the [square root in the count](results.html#r-center-factor)
with the [square root in the discovery time](results.html#r-center-time).
[Two high groups](results.html#r-high-halves) share the same limiting
proportions at fixed heights while contributing very different sums.
Compare [the mean height with the time left](results.html#r-time-height)
on a single high list, then [change the cutoff](results.html#r-top-clock)
to leave just three entries.
Finally [weight each entry by a power](results.html#r-three-clocks) and
compare the first and last columns. [The sum of squares](results.html#r-square-sum)
has particularly simple bounds. The [exact limiting share of the last column](results.html#r-power-limit)
uses a [comparison of competing words](results.html#r-preferred-word)
and [the distribution of their sources](results.html#r-biased-source).
[Chapter 22](Chapter22.html) gives the formal route from
[discoveries](results.html#r-discovery-mean) to [the exact profile identity](results.html#r-profile-series).

### One example, three questions

Read the path $27,41,62,31,47,71$ from left to right,
then try to recover the start from the other end.

1. **Who wins the column?** At time five the largest
   value on the five-bit band is 242 from 31. At time
   eight 27 reaches the same maximum. See [the two
   columns](results.html#r-fixed-time) (`WordGrowth.five_bits`).
2. **Who reaches 71 by time five?** The least start
   is 27. Replacing the path by its multiplier gives 28
   (`Multiplier.error71`). [This one-row error](results.html#r-worst-five)
   matters at a cutoff of 28. [A correction list](results.html#r-recovery-list)
   recovers every first date for a dyadic cutoff.
3. **How long can 27 keep winning?** At each depth $n$,
   run $27+2^n$ for $n$ steps. The [first smaller visitor](results.html#r-one-binary)
   occurs at depth 59. A visitor need only arrive by the
   deadline. [Boundedness](results.html#r-canonical-test)
   requires one such defeat for **every** fixed positive
   start. It still allows nontrivial cycles.

Keep 27 fixed as the target moves. Its first five
inverse estimates are right. At date five, the last
step of $11011$ violates [the two exact patterns](results.html#r-exact-shape).
For **any** positive start $x$ a run of $5x+1$ correct
estimates [forces a visit to one inside that run](results.html#r-exact-window).
The starting date of such a run is unknown in general.

Both paths also reach 4,616. For starts below 28 the
first date is 45 and the inverse estimate **never**
detects the peak. For starts below 32 the new maximum
appears at 42 from 31. [It is predicted at 45](results.html#r-peak-later)
using 27. The [two tables](results.html#r-two-tables)
give the count of missing heights at every date.

For another clock [count only odd inputs](results.html#r-odd-strict).
See the [guide](../../guide/README.md#which-comparison-do-we-need)
for the example of 7 and 29, the [report](../../research_report/README.md#what-the-inverse-test-can-decide)
for the general argument and the [research plan](../../CONTINUATION.md#what-changes-in-the-research-plan)
for the remaining questions.

### Reading path from records to discoveries

Start with [a peak near two maxima](results.html#r-wide-peak).
[Counting repeated heights](results.html#r-fiber-poly) and
[removing even starts](results.html#r-six-exceptions) explain
why a peak may have many witnesses. [Arrival times](results.html#r-odd-times)
compare paths of different lengths. To keep only the first,
study the [winning comparison](results.html#r-first-wins).
A [threshold for survival](results.html#r-critical-constant)
reappears in the [power of new heights](results.html#r-discovery-mean).
[Chapter 22](Chapter22.html) gives a worked example and the
limit. See also the [common intercept](results.html#r-sum-intercept)
at one and the [omitted tail](results.html#r-omitted-tail)
below one. For a **single** maximum, see how the same approximation
[misses the peak from 27](results.html#r-lost-peak). For a
**single** trajectory, [boundedness](results.html#r-prefix-bounded)
requires a statement for every fixed positive start.
In [Chapter 23](Chapter23.html), see [a plateau lasting 51 depths](results.html#r-copies-27)
and [the cutoff for all copies](results.html#r-fixed-cutoff).
Exercise 23.2 returns to [the two five-bit maxima](results.html#r-fixed-time)
from the opening chapter and identifies the earlier rival explicitly.
[Chapter 24](Chapter24.html) bounds [every maximizing start](results.html#r-rival-range)
and [checks both sides of the cutoff](results.html#r-test-copy) without being told to try 31.
The [correction list](results.html#r-recovery-list) finds a missed
record at five bits. At 46 bits [the last four rows](results.html#r-last-four)
are no longer enough to correct all misses.
In [Chapter 25](Chapter25.html), return to
[the path from 27 to 71](results.html#r-worst-five) to see why
[one shift](results.html#r-one-shift) can settle which path
to choose while [the error persists](results.html#r-repeat-five).
Then [move the starting value](results.html#r-one-binary)
and watch a [smaller visitor](results.html#r-canonical-test)
appear before the first drop of 79.

In [Chapter 26](Chapter26.html), give the visitor unlimited
time and [count only odd steps](results.html#r-syracuse-min).
The same two paths from 7 and 29 as in Chapter 18 now
give different answers for [two infinite classes](results.html#r-odd-strict).
The [fall cutoff](results.html#r-fall-visitor) and the
[active list](results.html#r-record-tree) together bound
[how often eventual success can differ from strict success](results.html#r-odd-mass).

In [Chapter 27](Chapter27.html), the same fall clock
gives [enough rows to correct a record](results.html#r-final-rows).
The two paths to compare are the one with the best
multiplier and the one from the minimum. On
[the path to 71](results.html#r-worst-five) they agree
and the estimate is still one too high. Try [choosing
the order](results.html#r-last-rise) to amplify the additions.
At [deadline 51](results.html#r-worst-51) this gives an
eight-row error, the worst possible at that deadline.
The [first-drop hypothesis](results.html#r-error-range)
is used only for the separate long-range statement.

[Chapter 28](Chapter28.html) tests the proposed order
by following [a shortest rival](results.html#r-short-window)
with [two integers](results.html#r-clear-cuts). Try time 19.
The last rise makes a two-row error into three. The
[exact formula through 8,192](results.html#r-worst-range)
uses three native checks and has a separate axiom list.

[Chapter 29](Chapter29.html) charges every step in
the coordinate $4x+1$. The [rotation average](results.html#r-turn-mean)
gives [a bound for every target](results.html#r-error-slope)
without the first-drop premise. To see why a worst-case
example has to change with the deadline, compare
[one fixed row](results.html#r-worst-row) with
[near equality](results.html#r-error-shape).

[Chapter 30](Chapter30.html) asks which starts could
approach that rate. The [count with edits](results.html#r-edit-weight)
gives a [strict gap for polynomial tables](results.html#r-table-gap).
The [finite margin](results.html#r-finite-margin) recovers
the largest error through a deadline by testing the
first binary period at each earlier time.

[Chapter 31](Chapter31.html) gives a [linear lower bound](results.html#r-bounded-winners)
[NoLean]. The [finite implication](results.html#r-capped-error)
in Lean assumes a uniform bound on the multipliers of
winning words at each length. A [seventeen-step example](results.html#r-no-child)
explains why extending one arbitrary winner is insufficient.
Compare [the same row at many times](results.html#r-missed-row)
with the exclusion of a fixed starting number for all time.

[Chapter 32](Chapter32.html) returns to the odd clock.
The [time limit for a fall budget](results.html#r-fall-duration)
bounds the number of possible depths for each fall count.
The [bound on a second visitor](results.html#r-visitor-range)
limits the number of starts at each depth.
The [sum of the rescaled exceptions](results.html#r-odd-total)
converges. [Proof and scope](../../research_report/visitor_sum.md)

[Chapter 33](Chapter33.html) compares the two clocks
on the same visit. The [three answers](results.html#r-agree-clocks)
agree through 1,024 steps, including on the smallest
representative. The [two periodicity laws](results.html#r-binary-ternary)
stand or fall together at any horizon. The
[least row attaining the best multiplier](results.html#r-right-path)
recovers the entire set seen in time in the checked ranges.
[Proof and scope](../../research_report/clock_agreement.md)

[Chapter 34](Chapter34.html) returns to a fixed component.
[One interval of rows](results.html#r-window-visit)
can reproduce every high visit. Counting the winning
visits there gives [a date for the last discovery](results.html#r-window-date)
if the interval loses by a common deadline. Otherwise
an escaping component would need [five permanent
winners in three bit lengths](results.html#r-five-winners).
[Proof and scope](../../research_report/escape_windows.md)

[Chapter 35](Chapter35.html) follows the two winners
as the table grows. [One row passing both tests or
many ordered pairs](results.html#r-joint-many)
would be needed in every large band. At a common target
the pairs [give different deadlines](results.html#r-shared-dates)
which break the ternary period.
[Proof and scope](../../research_report/shared_dates.md)

[Chapter 36](Chapter36.html) asks when rounding
the inverse gives the actual least source. Its
[sharp height limit](results.html#r-exact-height)
connects the first climb to every later deadline.
A [comparison of cycles with bit length](results.html#r-exact-spacing)
and a [binary digit identity](results.html#r-exact-cost)
give [a count on any interval](results.html#r-exact-count).
A single run of known length detects convergence.
[Proof and scope](../../research_report/exact_inverse.md)

[Chapter 37](Chapter37.html) compares [the two positive
error constants on escape](results.html#r-escape-constants)
with [eventual periodicity for all starts](results.html#r-periodic-errors).
[An entire list of discovery errors](results.html#r-discovery-errors)
settles at each fixed table size.
[Proof and scope](../../research_report/repeating_error.md)

[Chapter 38](Chapter38.html) allows extra time after the
first arrival. [One eventual delay per component](results.html#r-delay-law)
gives [the rate of growth of outstanding misses](results.html#r-miss-rates).
Read [the same 47 heights in two tables](results.html#r-same-forty-seven)
for a finite example.
[Proof and scope](../../research_report/miss_schedule.md)

[Chapter 39](Chapter39.html) changes the cutoff.
[The two thresholds](results.html#r-component-interval)
give a [boundedness criterion from record heights](results.html#r-bounded-records).
[One low predicted peak](results.html#r-peak-certificate)
in a larger table bounds every future height in the original one.
[Proof and scope](../../research_report/component_thresholds.md)

[Chapter 40](Chapter40.html) computes the early maximum
between powers of two. The least extra allowance to predict
all discoveries by their original dates can require an
entire binary period even with the records all correct.
[Guide](../../guide/extra_rows.md) · [Proofs](../../research_report/extra_rows.md)

[Chapter 41](Chapter41.html) returns to 27 and 31. It connects a
fixed-time maximum to consecutive missed records. A short search
gives $M(23,26)$ and two density theorems explain the difference
between counting table sizes and counting bit lengths.
[Guide](../../guide/missed_runs.md) · [Proofs](../../research_report/missed_runs.md)

[Chapter 42](Chapter42.html) considers all discoveries. The least
period in the cutoff is exactly $2^n$ for each $n\ge5$ even when
we ask only whether any extra row is needed.
[Guide](../../guide/discovery_period.md) · [Proofs](../../research_report/discovery_period.md)

[Chapter 43](Chapter43.html) uses the last exit from the starting
table to reduce the number of forward paths needed to correct the
maximum. A first visit with one or two falls always attains the
best multiplier, including when the estimate misses a record.
[Guide](../../guide/outside_cost.md) · [Proofs](../../research_report/outside_cost.md)

[Chapter 44](Chapter44.html) turns first drops into a certificate
for **every** future height. One compiled computation gives
convergence through $2^{32}$, two extremal times and a five-row
solution to the inverse problem.
[Guide](../../guide/drop_scan.md) · [Proofs](../../research_report/drop_scan.md)

[Chapter 45](Chapter45.html) recognizes later runs of records
after two falls. Three dates and a modular root for each
possible position of one fall suffice to test the rivals.
[Guide](../../guide/record_window.md) · [Proofs](../../research_report/record_window.md)

[Chapter 46](Chapter46.html) compares all rivals by counting
how many falls they save. Under a size condition, testing for
a missed record with a specified fall count requires only
polynomially many starting rows in the bit length.
[Guide](../../guide/fall_lag.md) · [Proofs](../../research_report/fall_lag.md)

[Chapter 47](Chapter47.html) tests one date using 71 residues
and their pairs. It gives the 64-bit peak, both endpoints of the
interval of winning table sizes and all 74 inverse estimates.
[Guide](../../guide/peak_interval.md) · [Proofs](../../research_report/peak_interval.md)

### Returning to competing starts

[§§9.1–6](Chapter09.html#module-collatz-optimum-2564902fb8)
ask when two paths can reach the same state at the same balance.

The growth and competition questions meet in Chapters 11 and 12. Here is a direct
route from the construction to the comparisons. The last column
opens the statements and their Lean proofs.

| Sections | What changes at this step? | Results by question |
| --- | --- | --- |
| [11.29–31](Chapter11.html#module-collatz-sharedprefix-fe1c798483) | Construct many climbs sharing a beginning, then read them as first returns. | [Many starts](results.html#r-many-starts) · [First returns](results.html#r-return-word) · [Growth of F](results.html#r-large-f) |
| [11.32–35](Chapter11.html#module-collatz-rewind-a8e468339c) | Allow extra time while keeping the same number of rises minus falls. | [Minimum](results.html#r-padded) · [First three](results.html#r-three-sources) |
| [11.36](Chapter11.html#module-collatz-dominance-1111d7a0ff) | Fix time and endpoint. What does spacing the falls buy us? | [First two](results.html#r-spaced-dominance) |
| [11.37](Chapter11.html#module-collatz-oddfront-ddae23d07a) | Fix only the number of rises and the endpoint. | [Odd depth](results.html#r-odd-front) |
| [11.38](Chapter11.html#module-collatz-risedeficit-8805ea8d52) | What does losing a rise cost? | [Price](results.html#r-rise-deficit) · [Extra time](results.html#r-all-pairs) |
| [11.39–40](Chapter11.html#module-collatz-rivalstates-1146851114) | Which slightly larger starts can actually meet us? | [Transitions](results.html#r-rival-automaton) · [Seven formulas](results.html#r-two-deficits) |
| [11.41](Chapter11.html#module-collatz-fivesources-6d2d7f9e93) | Which of the nearby starts is itself a visit? | [Delay](results.html#r-prefix-delay) · [Sources in the section](results.html#r-section-five) |
| [11.42–43](Chapter11.html#module-collatz-arrivalscreen-8dc80f6c92) | Can a rival match the visit count as well? | [Ten extra steps](results.html#r-ten-steps) |
| [11.44](Chapter11.html#module-collatz-equalreturns-78304f12c5) | What does the gap mean for two returns of $F$? | [Sharp family](results.html#r-return-match) |
| [12.1–4](Chapter12.html) | What is the smallest delay for a smaller start if the balances can differ? | [Fourteen steps](results.html#r-extra-rises) |
| [12.5–6](Chapter12.html#module-collatz-returnfactor-5b682f0704) | How can the same construction work at any return after the first? | [Prescribed visits](results.html#r-chained) |
| [12.7](Chapter12.html#module-collatz-returnratio-c84d6f2c2d) | How much of a head start can the rival erase? | [Exact threshold](results.html#r-landing-ratio) |
| [12.8](../Collatz/SpacedReturns.lean) | Why must a smaller rival use at least two jumps? | [One fall per jump](statements.html#note-N60) |
| [12.9–11](../Collatz/AgreementLimit.lean) | Can the last ten steps control when two paths must agree? | [Bound on falls](statements.html#note-N62) |
| [12.12–13](../Collatz/LaterRatio.lean) | How much does staying apart through jump two cost? | [Nineteen steps](results.html#r-later-ratio) |
| [12.14](../Collatz/MinimumStarts.lean) | Which starts beyond the verified interval can we exclude? | [A progression past the next power of two](results.html#r-minimum-starts) |

Try the exercise in each chapter before expanding **Solution**. Click
a Lean name once to see its documentation, statement and proof together.
Hover over a linked name or move to it with Tab to preview the
definition or theorem statement. Escape closes the preview. Try
[Chapter 2](Chapter02.html#decl-Collatz.indexStep) and follow the
dotted underline on `landing` inside `indexStep`. On a touchscreen a
tap goes straight to the declaration. Long previews have an ellipsis.
Nearby names remain available and wrap across the width of the page.
**Open all Lean** reveals the whole chapter. **Fold all** closes code,
proofs and source files. **Complete Lean
source** contains the original module, including imports and comments.
Press `/` inside a chapter to search both layers, or use
[Search Lean](lemma-index.html) to look across the book.

### Choosing an index

After [Related work and bibliography](index.html#literature), the
[Indices](index.html#indices) part gives four ways to find a result.
The same shortcuts appear at the top and bottom of the contents page.

| If you know… | Start here |
| --- | --- |
| A mathematical question | [Results by question](results.html) opens with the short tour and links to the strongest result for each question. |
| A numbered statement or a result from the notes | The [statement register](statements.html) gives its wording, status and source, including results without a Lean proof. |
| A Lean name such as `landing` | [Search Lean](lemma-index.html) covers public definitions, theorems and lemmas in the chapters and the optional Mathlib development. Filter by section or kind. The old lemma links still work. |
| A file, a private helper or a historical declaration | The [source index](sources.html) locates the file or declaration. Use **Used by** to follow a name into later arguments. |

The appendix ends with [Bonus: Complex Extension Fractal](../../complex-explorer/index.html).
Pick a point and follow its iterates. The two maps agree on integers
and can behave differently away from them. The colors record finite
numerical experiments. See the [mathematical conventions](../../complex-explorer/README.md#the-two-maps).

## Results by question

The [index of non-subsumed results](results.html) is a reading guide.
The [contents](index.html) suggest two paths, one through examples
and one through the main questions. The **Short tour** gives a first selection.
Choose **Highlights** for a wider view, or **All questions** to browse
the entire list. Searching by topic or Lean name and filtering by chapter
or proof type reach all entries. Reset brings back the tour.
The title carries **[NoLean]** when a written argument is still
needed for the full statement. A mixed entry also lists the formal
lemmas used in that argument. The optional Mathlib project distinguishes
a formally checked implication from its explicitly assumed hypotheses. Read the hypotheses of conditional
results before using them.

**Open question** marks an unresolved problem in a box of its own.
In the results index these boxes come after the proof links. The
proofs cover the preceding statements. An exercise with a solution
and a question used to introduce the next explanation are different.

When adding a result, update [results.json](results.json). Use a stable
anchor, chapter number, title and a short statement with its hypotheses.
Give Lean theorem names without the initial `Collatz.` and/or the path
of a written proof from the repository root. Use `definitions` for
one-click links to the underlying definitions and hypotheses, with
the same namespace convention. Use `analysis` for theorems or
definitions in the optional Mathlib project, in the form `File.name`.
Those declarations are embedded for offline reading. Use the optional
`open` field for one unresolved follow-up question. In chapter prose,
begin a separate paragraph with `**Open question**` and state exactly
what is missing.
If the new result implies
an older one in the same scope, replace the older entry and list its
name in `subsumes`. Keep incomparable hypotheses or conclusions separate.
Use `featured` for a highlight. For a short tour stop, also give
it a `start` label for the jump links. Keep that selection small.
The PDF reading guide and HTML tour use the same entries, in the
same order. The full result index follows the chapters in print.
The renderer checks names, paths, chapter coverage and links. Deciding
whether the mathematical implication holds is an editorial task.

## Open questions

The [open questions index](open-questions.html) searches marked questions
across the chapters, results and statement register. Filter by origin or
by whether the proposition is stated in Lean. Each entry leads back to
the full discussion. The printed chapters retain these questions in context.

A proposition definition records the claim without asserting it. For a
precise question, use a public `def Name : Prop := ...` in the chapter's
Lean module or in the Mathlib project. Start the narrative paragraph
with `**Open question**`. Within that paragraph write
``The Lean statement is (`Name`).`` using the qualified Lean name if
needed. The renderer checks that this link leads to a public definition.
Questions without a Lean statement remain searchable. Update the question
and its label if it is resolved.

## Related work

The [literature review](related-work.html) follows the questions in the
chapters. Author names link to papers when available. The numbers lead
to the [bibliography](related-work.html#bibliography), searchable by
author, title, DOI, arXiv identifier and year, including unaccented spellings.
A bibliographic record is labelled when no full text was identified.

[Other formalizations](related-work.html#lit-formalization) links the
published mathematics, external Lean projects and corresponding topics
here. The [reading note](../../research_directions/related-work-notes-2026-12-12/10-formalizations.md)
pins the versions. The [base 3/2 lesson](../Collatz/RationalDigits.lean)
takes up a question from that literature.

Edit the [reading guide](related-work.md) and use `[author](cite:key)` or
`[discussion](note:04-williams)`. The renderer resolves citation keys from
the guide’s [canonical catalogue](../../guide/bibliography_catalogue.json)
and [later references and link updates](register/reference-additions.json).
It prefers an arXiv copy, then a DOI, then a journal, archive or author
link. The offline pages include the references and the discussion. Opening
external articles or repository notes requires a connection.

## Statement register

The [register](statements.html) keeps the full catalogue at the back.
The opening of each chapter links to the corresponding topics. Search
for [S55](statements.html#guide-S55) to find a conditional theorem with
an open premise, [64.1](statements.html#report-64.1) for a numerical
bound, or [D22](statements.html#guide-D22) for a written argument.
Opening a row reveals the statement and its proof links in one click.

* The [report catalogue](../../guide/report_results.json) supplies the
  544 statements. The renderer checks the TeX and the PDF hashes.
  [Report locations](register/report-locations.json) associate the internal
  labels with printed numbers and pages. After publishing a new report,
  run `python3 scripts/report_locations.py` with PyMuPDF installed and
  the matching report build under `research_report/build/`.
* [Guide ranges](register/guide-ranges.json) select the statement and
  any needed setup for each of the [135 guide headings](../../guide/guide_theorems.json)
  from the assembled Markdown. These are references into existing text.
  Check the boundaries when changing the guide.
* [Notes](register/notes.json) give the content of selected unnumbered
  results, counterexamples and measurements from the longer sources.
  Search by N-number, for instance [N27](statements.html#note-N27)
  for an example of the extra bit needed to check the end of a run.
  Use a stable number and a distinctive line of the cited file in
  `at`. The renderer finds the line number or asks for a new anchor.
* [Topics](register/topics.json) supply short introductions to the
  notation. [Proof links](register/proofs.json) distinguish full and
  partial formalizations. Historical results link to the original
  set-theoretic Lean projects under their own assumptions. They are
  outside the Lean 4.37 build. An entry without a formalization defaults
  to **[NoLean]**. This classification concerns the statement as a whole.
  The original source gives the proof or assumptions, including results
  imported from the literature. The number of rows counts repeated
  formulations as separate entries.

## Finding a source

The [source index](sources.html) searches all public names in the core,
[optional Mathlib](../../lean-mathlib/README.md) and historical Lean projects.
Private core helpers have a separate group. Names in the core open
in their chapters. For the two other collections
the offline reader shows the declaration, including its proof or body,
and links to the enclosing file. For historical declarations it checks
each input file's SHA-256 and the total public count in its original
verification receipt. Those files were compiled against a separate
set-theoretic development. The receipts record their original scope.

Follow **Used by** from an open declaration to see its direct uses in
the current chapters and displayed Mathlib declarations. For example,
search the [users of landing](sources.html#uses-decl-Collatz.landing)
for `indexStep`. Each result is one declaration, regardless of the
number of occurrences. This is a list of references in source code.
It does not include all dependencies introduced during elaboration.
**Reset** returns to the full index.

This lookup also covers Markdown files under `research_directions`,
`collatz_ordinal` and `historical`, the guide and report supplements,
and the report's TeX inputs in reading order. Source files include old
plans and finite experiments as well as proofs. The complete lookup
tables are part of the HTML edition. The printed register links to the
corresponding sources on GitHub.

## Rebuild and check

Run from `lean/`. The renderer uses the pinned dependencies in the repository.
It was tested with Python 3.12, including isolated mode without site packages.

```sh
python3 -I -S scripts/render_chapters.py
python3 -I -S scripts/render_chapters.py --check
python3 -I -S scripts/check_reader.py
```

The build renders all chapters before replacing any published pages. It
checks module coverage, duplicate public names, Markdown math accounting
and the visible statement and folded solution of each listed exercise.
`--check` renders in a temporary directory and compares the pages and report.
`check_reader.py` rejects nested disclosures and checks local links and
each embedded source byte for byte. It compares the two navigation bars
on the contents page and checks the appendix destinations. It checks that each preview
has a target and that cross-references leave the displayed Lean text
unchanged. The [summary](chapters.render-report.json)
counts declarations recognized by the source parser. It does not certify Lean proofs.

Use Lean 4.37.0-rc1 for the mathematical checks. For the new lessons alone
use the first two commands. The third builds every library module, including
the existing finite certificates, without rerunning separate benchmark drivers.

```sh
lake build Collatz.GrowthLab Collatz.SearchLab
lake env lean CheckLessons.lean
lake build Collatz $(find Collatz -name '*.lean' | sort | sed -e 's|/|.|g' -e 's/\.lean$//')
```

### GitHub Pages

The [Pages workflow](../../.github/workflows/pages.yml) runs on pull
requests to `main` and on pushes to `main`. To enable publishing, select
**GitHub Actions** under **Settings → Pages → Build and deployment → Source**.
Pushes to `main` publish the checked book. You can also run **Publish
Collatz in Lean** manually on `main` from the Actions tab. Pull requests
only build and check the site. Only the deployment job receives Pages
and OpenID Connect write permissions.

To reproduce the two checks locally, run these commands from `lean/`
using a fresh directory for each build.

```sh
preview=$(mktemp -d)
python3 -I -S scripts/render_chapters.py --check --pages "$preview/collatz"
python3 -I -S scripts/check_reader.py --pages "$preview/collatz"
python3 -m http.server 8000 --bind 127.0.0.1 --directory "$preview"
```

Visit [the local preview](http://127.0.0.1:8000/collatz/) and use Ctrl+C
to stop the server. The site root contains the freshly rendered HTML,
the committed print PDF and the explorer under `complex-explorer/`.
Only the explorer links change for this layout. The offline pages keep
their repository-relative links. The workflow uses the bundled reader
dependencies and checks the staged pages against the sources. Run the
Lean and print checks separately when updating those editions.

### Links generated by Lean

An ordinary HTML rebuild uses the checked-in
[reference table](register/lean-references.json). The table records
project identifiers resolved by Lean 4.37's `.ilean` files. Positions
are relative to non-comment text so that editing a paragraph or
docstring leaves the references intact. If Lean code changes, rebuild
the affected modules before regenerating the table and HTML.

```sh
# After the fast Lean build above, if only that library changed
python3 -I -S scripts/lean_references.py --core

# For changes to both libraries or to lean-mathlib
(cd ../lean-mathlib && lake build CollatzAnalysis)
python3 -I -S scripts/lean_references.py
python3 -I -S scripts/lean_references.py --check
```

Then run the three HTML commands above. The last reference check
needs both builds. The `--core` option leaves the unchanged analysis
rows in place, so it does not revalidate Mathlib dependencies. It
rejects edited analysis code or missing destinations.

In individual declaration panels, dotted links follow resolved uses
to their project declarations. A field or constructor may lead to
the structure or inductive type that defines it. We omit self-links,
locals, library names outside the book and private Mathlib helpers.
The historical projects have previews of their recorded declarations.
Their internals and the complete-file views are plain source.
Names in prose link by unambiguous book lookup, so qualify
ambiguous names. The [formal-arithmetic example](https://vkuncak.github.io/formal-arithmetic/Chapter02.html)
uses theorem previews on prose links. Here the previews also cover
definitions, unopened declarations, links in code and the indexes.

The [axiom receipt](../lessons_verification.txt) covers the 19 theorems in
the three lessons. The module inventory includes all of `lean/Collatz/` and the
precompiled checker `lean/PrefixScan.lean`.
The import-only root, the standalone `Check*.lean` drivers and the historical
projects under `collatz_ordinal/` remain separate.

## Print edition

The PDF generator reads the same HTML pages, including the introduction,
diagrams, exercises, solutions and result statements. It adds page
numbers, a linked table of contents and bookmarks. Select a linked Lean
name to visit the source at the corresponding line on GitHub. The HTML
edition lets you open the proofs offline. Make content changes in the
Lean comments, manifests or result entries, then rebuild the HTML first.
The print edition puts the [Alick and Marshall credit](sources.html#gelfond-credit)
at the end of Related work. It links to the notice and license at the
same revision as the sources. The HTML source index embeds both texts.

Only printing requires extra packages. From `lean/`, use Python 3.12
in a virtual environment with [these dependencies](../scripts/requirements-print.txt).
The script uses system Chromium if available. For a separate browser run
`python3 -m playwright install chromium` and specify its path with
`--chromium` if necessary. Noto Serif, Noto Sans and DejaVu Sans Mono
are the preferred fonts. KaTeX is already in the repository.

```sh
python3 -m pip install -r scripts/requirements-print.txt
python3 -I -S scripts/render_chapters.py --check
python3 scripts/print_book.py --ref "$(git rev-parse HEAD)"
python3 scripts/print_book.py --check
```

Use the commit that contains the HTML and Lean sources for `--ref`
so line links survive later edits. The output is `book/Collatz-in-Lean.pdf`.
Use `--output .lake/preview.pdf` to review a build without changing the
published copy.

Chromium lays out the book once. The generator fills the reserved page
number column in the contents, reading paths and statement register
from the destinations of the printed links. A second layout could move
those same destinations. The check reads the saved PDF and compares
each printed number with its link. It also checks the HTML, the PDF
input fingerprint, the authority notice, the bookmark titles and hierarchy,
and the structure of the links.
It does not need network access.

## Extend a lesson

1. Start each chapter with a `/-!` block headed `# Chapter overview`
   in its first module. Introduce the question, give the reader a reason to
   care about it and explain the vocabulary in ordinary language. Put the
   Lean name in parentheses beside a definition, as in (`WordGrowth.M`).
   Use one name per link. The renderer places this block before the first
   lesson and checks the parenthesized names.
2. Write top-level `/-! ... -/` comments between complete declarations.
   Begin with the question, define the notation, and give a small example.
   Keep `/-- ... -/` immediately attached to its Lean declaration. The
   renderer retains these notes in the formal layer and uses them in previews.
3. Use dollar delimiters for math and backticks for Lean names. Unambiguous
   names link to their declarations. The chapter manifest supplies the
   section title, replacing the first level-one heading in the opening note.
4. Follow [Trace](../Collatz/Trace.lean) for folded proofs and exercises.
   Use `## Exercise 1.1`, a visible `**Statement.**` paragraph and a
   `<details class="proof" markdown="1">` block with `<summary>Solution</summary>`.
   Add the number to `expected_exercises` in the corresponding
   [chapter manifest](chapter01.json). Include a new module exactly once.
   Optional detours use a letter after the number, as in
   [chapter01A.json](chapter01A.json) with number `"1A"`.
   Add them in reading order in the statement register too.
   This preserves existing chapter numbers and URLs.
5. Build changed Lean modules, regenerate the book, run both checks, and
   commit the comments, manifests, pages and summary together.

The [chapter renderer](../scripts/render_textbook.py), [book driver](../scripts/render_chapters.py)
and bundled assets come from [vkuncak/jech-formal at d1e620e](https://github.com/vkuncak/jech-formal/tree/d1e620e5f5ba43c73579f1689542a2fde6886944/scripts).
This adaptation uses the Collatz module inventory and Lake commands above.
Jech's separate compiled inventory and book-specific audit are outside
this project. The [dependency inventory](../scripts/textbook_assets/dependencies.json)
and bundled licenses accompany the reader.
