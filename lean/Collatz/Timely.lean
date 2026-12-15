import Collatz.CoefficientSearch
import Collatz.DropClock
import Collatz.RecordScores

/-!
# Chapter overview

The last chapter certified a record by locating just two
falls. A search for **convergence** has to handle many more
falls. Can we still certify entire groups of starting values
by looking at their parity words?

We work with the shortcut (`T`). A rise is an odd step and a
fall is a halving. The **first drop** (`Lesson.dropTime?`)
from $x\ge2$ is the first time the value is strictly below $x$.
One fall need not suffice. If we prove that every start
from 2 to $N$ has such a drop, strong induction gives
convergence through $N$ (`DropScan.Deadline.reaches`).

We will compute the first drop by adding 27,767 per rise
and subtracting 47,468 per fall. This works for every
start up to a sharp time limit. The same counter helps
with [band maxima](Chapter04.html) and [inverse estimates](Chapter27.html).
Keep three different bounds in mind. The size of a start,
the time until a drop and the number of bits needed to
compute the test play different roles.
-/

/-!
# What must the counter detect?

Write $h_i$ for the number of odd inputs through $i$
steps (`oddCount`). Ignoring the added ones gives
$T^i x\ge x\,3^{h_i}/2^i$. So a drop requires
$3^{h_i}<2^i$. The reverse implication can fail for
a later visit. From 7, step seven drops to 5 and
step eight climbs to 8 with multiplier still below one.

We only ask that **while** all values through $i$
are at least $x$ (`DropScan.BeforeDrop`), the
multiplier be at least one (`DropScan.Timely`).
Then the two bounded searches agree, even when both
report no crossing (`DropScan.timely_search`).
To cover a finite interval, it suffices to check up
to a known drop deadline. After a drop, the premise
about all earlier times is false.
-/

namespace Collatz.DropScan
open WordGrowth WordComparison Lesson

variable {x y i j t k b N D L P Q : Nat}

def BeforeDrop (x t : Nat) := ∀ j≤t, x≤walk j x
def Timely (x t : Nat) := BeforeDrop x t → 2^t≤3^oddCount t x

theorem timely_search (a : ∀ t≤b, Timely x t) :
    dropTime? x b=coefficientDrop? x b := by
  induction b with
  | zero => simp [dropTime?,coefficientDrop?,first?,walk,orbit,oddCount]
  | succ b ih =>
    specialize ih (fun i l => a i (by omega))
    unfold dropTime? coefficientDrop? at ih ⊢
    rw [first?,first?,← ih]
    cases e : first? (fun i => decide (walk i x < x)) b with
    | some v => rfl
    | none =>
      have p := first_spec (fun i => decide (walk i x < x)) b
      rw [e] at p
      have r : walk (b+1) x < x ↔ 3^oddCount (b+1) x < 2^(b+1) := by
        refine ⟨drops,fun lt => Nat.lt_of_not_ge (fun ge => Nat.not_lt_of_ge
          (a (b+1) (Nat.le_refl _) ?_) lt)⟩
        intro j h
        rcases Nat.lt_or_eq_of_le h with u|rfl
        · simpa using p j (by omega)
        exact ge
      simp [r]

theorem high_timely (g : Accurate N D) (h : N≤x) (d : t≤D) : Timely x t := by
  intro high
  exact Nat.le_of_not_gt fun c => Nat.not_lt_of_ge (high t (Nat.le_refl _))
    ((g.next h d (fun i l => high i (Nat.le_of_lt l))).mpr c)

theorem Deadline.timely (p : Deadline N D) (g : Accurate k D)
    (s : ∀ x, 2≤x → x<k → ∀ t, Timely x t)
    (pos : 2≤x) (size : x≤N) (t : Nat) : Timely x t := by
  rcases Nat.lt_or_ge x k with l|l
  · exact s x pos l t
  obtain ⟨i,c,r⟩ := p x pos size
  intro high
  have t1 := Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge (high i le) r
  exact high_timely g l (by omega) high

theorem Deadline.search_all (p : Deadline N D) (g : Accurate k D)
    (s : ∀ x, 2≤x → x<k → ∀ t, Timely x t)
    (w : Accurate N L) (pos : 2≤x) (len : b≤L) :
    dropTime? x b=coefficientDrop? x b := by
  apply timely_search
  intro t lt
  rcases Nat.le_total x N with h|h
  · exact p.timely g s pos h _
  exact high_timely w h (Nat.le_trans lt len)

theorem Deadline.exits (p : Deadline N D) (l : 2≤k) (h : 2^k≤N) : ExitBy k D := by
  intro x e
  have b := Nat.lt_of_lt_of_le e.2 h
  have g : 2≤x := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k-1)) e.1
  obtain ⟨i,d,r⟩ := p x g (Nat.le_of_lt b)
  refine ⟨i,?_,d,Nat.lt_trans r e.2⟩
  cases i with
  | zero => exact (Nat.lt_irrefl _ r).elim
  | succ i => omega

end Collatz.DropScan
