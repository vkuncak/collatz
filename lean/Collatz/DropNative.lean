import Collatz.DropOrdinary

/-!
# The single compiled check

Here the conditional statements become numerical results.
Use 26 splits, batches of 64 and at most 38 jumps of
length 11. That takes at most $26+38\cdot11=444$ steps.
The detailed fallback can use the full 447. The arithmetic
bounds in `DropScan.certified32` are tiny checks by comparison.

The equality `DropScan.checked32` is verified by
`native_decide`. Its extra axiom records trust in the compiled
evaluation. All the numerical **upper** bounds here inherit
it. The generic proofs, the two individual trajectories
and the five-row arithmetic above do not require this axiom.
The [kernel-only interval](results.html#r-verify) remains a
separate result.

Build the optional module with `lake build Collatz.DropNative`
from the Lean project. Then run `lake env lean CheckDrop32.lean`
to inspect the dependencies. Building via Lake loads the compiled
checker automatically.
-/

namespace Collatz.DropScan

open WordGrowth FirstRows BandRecord WordComparison

theorem checked32 : check goal32 26 6 11 38 = true := by native_decide

theorem certified32 : Certified goal32 (2^32) :=
  fun _ a l => check_sound checked32 (by decide) (by decide) a l

theorem reaches32 {x : Nat} (pos : 0 < x) (le : x ≤ 2^32) :
    Reaches T x 1 := certified32.deadline.reaches pos le

theorem ordinary32 {x : Nat} (pos : 0 < x) (le : x ≤ 2^32) :
    Reaches ordinary x 1 := (reaches_one_iff x).mpr (reaches32 pos le)

theorem deadline32 (D : Nat) : Deadline (2^32) D ↔ 447 ≤ D := by
  refine ⟨necessary32,fun h x a l => ?_⟩
  obtain ⟨j,q,u⟩ := certified32.deadline x a l
  exact ⟨j,Nat.le_trans q h,u⟩

theorem closed32 {t : Nat} (l : 447 ≤ t) : width T (2^32) t = 0 :=
  (certified32.deadline.returns (by decide)).closed l

/-!
## What the theorem says about $M$

The [64-bit maximum](results.html#r-maximum-64) allowed 73
steps. Here we have a smaller band and **no time limit**.
The exact equality $M(32,189)=H$ makes the running maximum
equal to $H$ forever starting at 189 (`DropScan.record32`).
Future single columns can be lower. The deadline for the
first drop (`DropScan.deadline32`) is longer, and gives
no direct bound of 447 on the time needed to reach 1.
-/

theorem all_time32 {x : Nat} (size : x ≤ 2^32) (t : Nat) :
    walk t x ≤ 3562942561397226080 ∧ (walk t x = 3562942561397226080 → 189 ≤ t) := by
  have a := certified32.all_time (by decide) (by decide) size t
  unfold Allowed goal32 at a
  dsimp only at a
  omega

theorem record32 :
    M 32 189 = 3562942561397226080 ∧ Fresh 32 189 ∧
    ∀ t, runningMax 32 t = 3562942561397226080 ↔ 189 ≤ t :=
  certified32.record (by decide) (by decide) (x:=4015548263)
    (by unfold bits; decide) peak32

theorem least32 {n : Nat} (late : 189 ≤ n) :
    Multiplier.leastInput n 3562942561397226080 = (pair32 n).1 ∧
    Multiplier.profileStart n 3562942561397226080 = (pair32 n).1 + gap32 n ∧
    Multiplier.AtProfile n 3562942561397226080 (pair32 n).1 (pair32 n).2 :=
  certified32.table late

theorem gate32 {x t : Nat} (size : x ≤ 2^32) :
    walk t x = 3562942561397226080 ↔
    ∃ s, walk s x = 4015548263 ∧ s+189=t :=
  certified32.gate size

theorem glide32 (D : Nat) : OrdinaryDeadline (2^32) D ↔ 729 ≤ D :=
  certified32.glide D

theorem ordinary_peak32 {x : Nat} (size : x ≤ 2^32) (n : Nat) :
    orbit ordinary n x ≤ 7125885122794452160 ∧
    (orbit ordinary n x = 7125885122794452160 → 326 ≤ n) :=
  certified32.ordinary_peak size n

/-!
## Where could a further saving come from?

For a height problem a drop lets us restart on a smaller
row. For convergence alone, even a meeting with a smaller
row suffices. Such a meeting may lose the date or a record
unless its prefix is checked separately. A density estimate
predicts how many rows may remain without specifying them.

**Open question.** Can a uniform estimate on the surviving
rows certify a whole larger interval with substantially less
work than checking their high-bit lifts individually?
-/

end Collatz.DropScan
