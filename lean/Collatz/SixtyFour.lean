import Collatz.RecordNodes

/-!
# What is the largest value reached in 73 steps from 64 bits?

Take every start $2^{63}\le x<2^{64}$. The answer is
$$
  H=14347569155284272339461489915042 .
$$
It is first reached at time 73. One witness is
$18045084708591108095$. The lower bound just runs that
single trajectory. The upper bound must exclude all other
rows and all earlier times.

There are only nine extra steps after the first 64.
By the deadline test (`BandRecord.Room`) at most three falls
can occur before the cut on any winning trajectory. The two
tests on the first 63 bits leave 37,694 starts. Each node
already knows the state to use at time 64. We only need the
remaining nine steps.

This first computation uses `native_decide` for the **upper**
bound and thus trusts Lean's compiler. The single trajectory,
the reduction to the finite check and its soundness use the
ordinary kernel. This is an exact maximum for a short time
interval. The question of how long all these inputs take to
reach one is separate.

[Chapter 47](Chapter47.html) gives a second proof
(`FallResidue.maximum64_kernel`) with only the
standard axioms. It counts falls in a different way
and finds exactly which larger and smaller tables
give the same maximum.
-/

namespace Collatz.BandRecord

open WordGrowth WordComparison

theorem witness64 : bits 64 18045084708591108095 ∧
    walk 73 18045084708591108095 = 14347569155284272339461489915042 := by
  unfold bits
  decide +kernel

theorem checked64 : certificate 63 9 14347569155284272339461489915042 73 = true := by
  native_decide

theorem maximum64 : runningMax 64 73=14347569155284272339461489915042 ∧
    M 64 73=14347569155284272339461489915042 ∧ Fresh 64 73 :=
  certified (d:=63) (r:=9) (u:=73) (x:=18045084708591108095) checked64
    (by decide) witness64.1 witness64.2

end Collatz.BandRecord
