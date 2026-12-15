import Collatz.VisitorScan

/-!
# When changing the clock is safe

**Theorem (Lean with one native check).** For every
$x>0$, the multiplier, time and rise tests give the
same answer (`Multiplier.AgreeTests`) if any **one**
of these conditions holds.

| What we restrict | Sufficient condition | What may vary |
| --- | --- | --- |
| Start | $x<2^{20}$ | All times |
| Shortcut time | $n\le1024$ | All positive starts |
| Number of falls | $e\le341$ | Start and number of rises |

In the third line $n$ need not be small. For instance
$x=2^{2000}-1$ can take two thousand rises before
its first fall. It is eligible at that time even
though the first two lines do not apply.

The finite part is `Multiplier.checked_million`.
It checks the rows below $2^{20}$ including a
harmless check at zero. This uses `native_decide`,
so correctness relies on compiled evaluation.
[The general implication](results.html#r-table-criterion)
is independent of that computation.

## Consequence for the odd map

A winning $n$-step visit with $h\le646$ rises needs
$n\le1024$, because $2^n\le3^h\le3^{646}<2^{1025}$.
Thus there are no exceptional valuation classes
through odd depth **646**. On these classes the test
for all sufficiently large members (`Multiplier.EventualOdd`)
is equivalent to the test for every positive member
(`Multiplier.StrictOdd`). We do not need to list
the possible sequences of valuations.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth InverseTime

variable {x n h e : Nat}

theorem checked_million : ∀ x : Fin (2^20), checkRow 1024 256 x.val=true := by
  native_decide

theorem agree_ranges (p : 0<x) (l : x<2^20 ∨ n≤1024 ∨ falls n x≤341) :
    AgreeTests x n :=
  three_tests p checked_million l

theorem short_rise_time (p : ¬Loss x n) (a : oddCount n x≤646) : n≤1024 := by
  have b := Nat.lt_of_le_of_lt (Nat.le_trans (test_bound p)
    (Nat.pow_le_pow_right (by decide) a)) (by decide +kernel : 3^646<2^1025)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp b
  omega

theorem no_exception (l : x<2^20 ∨ h+e≤1024 ∨ e≤341 ∨ h≤646) :
    ¬LiftException h e x := by
  rintro ⟨p,a,g,q⟩
  have r : falls (h+e) x=e := by have := split_count (h+e) x;omega
  have w := fun k : h≤646 => short_rise_time g (by omega)
  exact q ((odd_prefix_iff ..).mpr ((agree_ranges p (n:=h+e) (by omega)).2.2.mp g))

theorem cylinder_ranges (o : x%2=1)
    (l : x<2^20 ∨ totalCost h x≤1024 ∨ totalCost h x-h≤341 ∨ h≤646) :
    EventualOdd x h ↔ StrictOdd x h := by
  refine ⟨?_,fun p => ⟨p.1,0,fun z _ => p.2 z⟩⟩
  intro p
  have w := (eventual_odd_iff o h).mp p
  refine ⟨p.1,?_⟩
  intro z q s
  by_cases t : 2^totalCost h x≤z
  · exact odd_safe o w q s t
  have f : OddFirst z h := ⟨q,by rw [← s.cost,Nat.pow_succ'];omega⟩
  have b := (odd_first_iff q h).mp f x o s.flip
  obtain ⟨j,u⟩ := (valuations_class q b h).mp ⟨o,s.flip⟩
  have win : ¬Loss z (totalCost h z) := by
    rw [Nat.pow_succ,Nat.mul_assoc] at u
    intro r
    have a := (loss_shift (t:=totalCost h z) z (2*j)).mpr r
    rw [← u,← s.cost] at a
    exact w a
  have d := (odd_clock q h).2.1
  have pos : 0<z := by omega
  have i := fun a : h≤646 => short_rise_time win (by omega)
  have g : falls (totalCost h z) z=totalCost h x-h := by rw [falls,d,s.cost]
  rw [off_trunk_iff q (p.1.transfer s),syracuse_iff q,odd_prefix_iff]
  have := s.cost
  exact (agree_ranges pos (n:=totalCost h z) (by omega)).2.2.mp win

/-!
**Open question** Is there any positive start and time
at which the tests disagree? A first disagreement has
to occur beyond all three ranges. The arrival inequalities
would force a second row very close to the first. The
bounds on the [total exceptional fraction](Chapter32.html)
still allow isolated examples.
-/

end Collatz.Multiplier
