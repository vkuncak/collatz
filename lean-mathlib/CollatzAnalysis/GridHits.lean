import CollatzAnalysis.GridCase
import CollatzAnalysis.LiftEstimate

/-!
# What an exceptional pair of counts would require

Suppose the minimum is at least $M=2^{71}$ and the period and
odd count are the first pair in the list. The hypotheses
refer to this particular hypothetical cycle. No external
verification is used in the counts.

* At least 70,435,401 odd inputs are below $\lfloor4M/3\rfloor$.
* At least 6,576,546,065 are below $3M/2$.
* At least 26,094,878,059 are below $2M$.

The first two sets consist of local minima (`LiftCut.low`).
All those in the first set are 3 modulo 4. If the coverage
below $M$ is available, they are 7 modulo 12. Coprimality also
means that every occurrence counted here is a different value.
-/

namespace CollatzAnalysis.Grid.First

open Real Collatz FloorRank LiftCut

theorem many {x H B : ℕ} (c : MinCycle x steps) (o : oddCount steps x=odds)
    (floor : 2^71 ≤ x) (room : H≤2^72)
    (comparison : (B:ℚ)<3*H/(D+1)-odds/(2*(6931471803/10000000000:ℚ))-1/2) :
    B+1 ≤ smallOdd H steps x := by
  have size (i : ℕ) : H≤2*walk i x := by
    have a := c.lower i
    omega
  have k := frequency c.loop o cop (by decide) (by norm_num [D]) gap size
  have b : ((B:ℚ):ℝ) <
      ((3*H/(D+1)-odds/(2*(6931471803/10000000000:ℚ))-1/2:ℚ):ℝ) := by exact_mod_cast comparison
  push_cast at b
  have l : (6931471803:ℝ)/10000000000<log 2 := by linarith only [log_two_gt_d9]
  have j : (odds:ℝ)/(2*log 2)≤odds/(2*(6931471803/10000000000:ℝ)) := by
    gcongr
  push_cast at k j
  have v : (B:ℝ) < smallOdd H steps x := by
    refine lt_of_lt_of_le b (le_trans ?_ k)
    linarith only [j]
  exact Nat.succ_le_of_lt (by exact_mod_cast v)

theorem thresholds {x : ℕ} (c : MinCycle x steps) (o : oddCount steps x=odds)
    (floor : 2^71 ≤ x) :
    70435401 ≤ smallOdd (4*2^71/3) steps x ∧
    6576546065 ≤ smallOdd (3*2^70) steps x ∧
    26094878059 ≤ smallOdd (2^72) steps x :=
  ⟨many (B:=70435400) c o floor (by decide) (by decide +kernel),
   many (B:=6576546064) c o floor (by decide) (by decide +kernel),
   many (B:=26094878058) c o floor (by decide) (by decide +kernel)⟩

theorem distinct_values {x i j : ℕ} (c : MinCycle x steps) (o : oddCount steps x=odds)
    (lt : i<j) (early : j<steps) : walk i x ≠ walk j x :=
  LiftCut.distinct c.loop o cop lt early

theorem first_level {x i : ℕ} (c : MinCycle x steps)
    (floor : 2^71 ≤ x) (h : walk i x<4*2^71/3) :
    walk i x%4=3 ∧ (LapPeriod.Below (2^71) → walk i x%12=7) :=
  ⟨low_four c floor (by omega),fun verified => seven c (by decide) floor verified (by omega)⟩

end CollatzAnalysis.Grid.First
