import Collatz.PeakInterval

/-!
# A change of more than eight hundred quadrillion rows

Use $s=71$, $r=(2^{71}+1)/3$. Consider the three numbers

| Meaning | Value |
| --- | ---: |
| First table size $D$ | 18045084708591108096 |
| Last table size $N$ | 18850102353639809023 |
| Height $H$ | 14347569155284272339461489915042 |

The entire upper check on distant rows consists of
**71 single residues and 5,041 pairs** (`FallResidue.residue64`).
The row $D-1$ attains $H$ at step 73. Row $N$
beats it at the same step. The theorem
`FallResidue.plateau64` gives the exact answer on
every interval $0\le x<m$. The peak equals $H$ if
and only if $D\le m\le N$.

There are 805,017,645,048,700,928 such table sizes.
One is $2^{64}$. The winning start lies in its upper
half. Thus this calculation proves the original
64-bit statement (`FallResidue.maximum64_kernel`).
The single-residue, pair and witness checks all use
`decide +kernel`. The earlier proof via a compiled
calculation remains available for comparison
(`BandRecord.maximum64`).
-/

namespace Collatz.FallResidue

open FirstRows WordGrowth Multiplier WordComparison BandRecord

def low64 : Nat := 18045084708591108096
def high64 : Nat := 18850102353639809023
def value64 : Nat := 14347569155284272339461489915042

theorem residue64 : twoCut low64 high64 73 := by
  apply fewer_cut (r:=(2^71+1)/3) (s:=1) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem hit64 : walk 73 (low64-1)=value64 ∧ falls 73 (low64-1)=2 ∧
    walk 73 high64=14987635218707152666383881925614 ∧ value64<walk 73 high64 ∧
    high64+1-low64=805017645048700928 := by decide +kernel

theorem top64 :
    TableRecord high64 73 value64 ∧ ¬Predicted low64 73 value64 ∧
      ∀ v<high64, ∀ j≤73, walk j v=value64 → v=low64-1 ∧ j=73 :=
  two_max (k:=64) (by decide) (by decide) (by decide) (by decide)
    (by decide) residue64 (by decide) (by decide) (by decide) hit64.1

theorem plateau64 (m : Nat) :
    (peakAt m 73 value64 ↔ low64≤m ∧ m≤high64) ∧
    (peakThrough m 73 value64 ↔ low64≤m ∧ m≤high64) ∧
    (TableRecord m 73 value64 ↔ low64≤m ∧ m≤high64) := by
  have p := plateau top64.1 top64.2.2 hit64.1 hit64.2.2.2.1 m
  rwa [show low64-1<m ↔ low64≤m by unfold low64;omega] at p

theorem maximum64_kernel :
    runningMax 64 73=14347569155284272339461489915042 ∧
    M 64 73=14347569155284272339461489915042 ∧ Fresh 64 73 :=
  table_to_band (by decide : 0<64)
    ((plateau64 (2^64)).2.2.mpr (by decide)) (by unfold bits;decide) hit64.1

end Collatz.FallResidue
