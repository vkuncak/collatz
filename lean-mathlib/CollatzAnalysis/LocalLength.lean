import Collatz.StepCounts
import CollatzAnalysis.GridWeight
import CollatzAnalysis.Periods17

/-!
# How long a shortcut period can we rule out locally?

We now use the interval through $2^{22}$ checked in the
elementary project. There is no external verification premise.
This counts shortcut steps and odd inputs. The earlier bound
for 17 counts visits to a residue class instead.

First use the suffix estimate to trap the ratio of the counts
between two adjacent fractions. The only remaining pair below
the proposed thresholds is their mediant. The balanced-word
bound excludes this last pair. No new orbit search is needed.
-/

namespace CollatzAnalysis.Grid.Local

open Real Collatz FloorRank WordGrowth Gelfond

theorem between {x P : ℕ} (c : MinCycle x P) (floor : 2^22≤x)
    (short : P≤14320) :
    1054*oddCount P x < 665*P ∧ 7621*P < 12079*oddCount P x := by
  obtain ⟨lt,pos⟩ := CyclePair.positive c
  constructor
  · have cert : Farey.check 12079 7621 1054 665 13133 (1/2000) := by decide +kernel
    have h := (Farey.edges cert).1
    by_contra! bad
    have bh : (665:ℝ)*P ≤ 1054*oddCount P x := by exact_mod_cast bad
    have a := mul_le_mul_of_nonneg_right bh (log_pos (by norm_num : (1:ℝ)<2)).le
    have z := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) (oddCount P x))
    unfold Lam at z pos
    push_cast at z
    linarith only [a,z,pos]
  · by_contra! bad
    have g := CyclePair.slope (D:=22300000) (by decide) (by decide) (by decide)
      c.pos bad (by decide +kernel)
    have k := CyclePair.price c (CyclePair.scale lt (by decide) g)
    have count := split_count P x
    have rises := c.counts.1
    have low := Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 floor)
    have up := Nat.mul_le_mul_left (falls P x) (Nat.add_le_add_left short 22300000)
    rw [Nat.mul_add 2 x 1,Nat.add_mul] at k
    omega

theorem mediant {P O : ℕ} (a : 1054*O < 665*P) (b : 7621*P < 12079*O)
    (small : P<14187 ∨ O<8951) : P=13133 ∧ O=8286 := by
  let i := 665*P-1054*O
  let j := 12079*O-7621*P
  have r : 1 ≤ i := by unfold i; omega
  have s : 1 ≤ j := by unfold j; omega
  have t : P=12079*i+1054*j := by unfold i j; omega
  have u : O=7621*i+665*j := by unfold i j; omega
  have small_i : i=1 := by omega
  have small_j : j=1 := by omega
  omega

theorem exclude {x : ℕ} (c : MinCycle x 13133)
    (o : oddCount 13133 x=8286) (floor : 2^22≤x) : False := by
  have gap : 1/((2007:ℕ):ℝ)<Lam 13133 8286 :=
    logGap (by decide) (by decide) (by decide +kernel)
  have v := price (p:=13133) (q:=8286) (d:=1) c o (by decide +kernel)
    (by decide) (by norm_num) gap
  have f : (2:ℝ)^22 ≤ x := by exact_mod_cast floor
  push_cast at v
  linarith only [v,log_two_lt_d9,mul_le_mul_of_nonneg_right f
    (log_pos (by norm_num : (1:ℝ)<2)).le,log_two_gt_d9]

theorem at_minimum {x P : ℕ} (c : MinCycle x P) (floor : 2^22≤x) :
    14187≤P ∧ 8951≤oddCount P x := by
  by_contra! bad
  have rises := c.counts.1
  obtain ⟨a,b⟩ := between c floor (by omega)
  obtain ⟨rfl,o⟩ := mediant a b (by omega)
  exact exclude c o floor

theorem length {x P : ℕ} (cycle : NontrivialCycle x) (pos : 0<P) (loop : walk P x=x) :
    14187≤P ∧ 8951≤oddCount P x := by
  obtain ⟨_,c,floor,odd⟩ := at_start (by decide) Lap.verified22 cycle pos loop
  rw [← odd]
  exact at_minimum c floor

theorem ordinary_length {x n : ℕ} (cycle : NontrivialOrdinaryCycle x) (pos : 0<n)
    (loop : orbit ordinary n x=x) : 23138≤n :=
  StepCounts.transfer (P:=14187) (O:=8951) (fun c h l => length c h l) cycle pos loop

/-- This much larger bound is conditional. Its interval beyond
$2^{71}$ is an explicit additional hypothesis. -/
theorem ordinary_sparse {x n : ℕ} (base : LapPeriod.Below (2^71))
    (extra : Coverage 4 176343253) (cycle : NontrivialOrdinaryCycle x)
    (pos : 0<n) (loop : orbit ordinary n x=x) : 541770599524≤n :=
  StepCounts.transfer (P:=332185122221) (O:=209585477303)
    (fun c h l => sparse75 base extra c h l) cycle pos loop

theorem ordinary_weighted {x n : ℕ} (base : LapPeriod.Below (2^71))
    (extra : WeightedCoverage) (cycle : NontrivialOrdinaryCycle x)
    (pos : 0<n) (loop : orbit ordinary n x=x) : 541770599524≤n :=
  StepCounts.transfer (P:=332185122221) (O:=209585477303)
    (fun c h l => weighted base extra c h l) cycle pos loop

end CollatzAnalysis.Grid.Local
