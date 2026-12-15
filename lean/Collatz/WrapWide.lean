import Collatz.Wrapped
import Collatz.DropNative

/-!
# What carries over to 64 bits?

One bridge goes **from exact arithmetic to the machine**.
A later [all-time height bound](Chapter44.html)
(`DropScan.all_time32`) proves that, starting at any
$x\le 2^{32}$, every exact shortcut result is at most
$$
         H=3\,562\,942\,561\,397\,226\,080<2^{63}.
$$
Even **twice** this value fits in 64 bits. No odd numerator
can overflow, so both trajectories agree at every date
(`Wrap.same64`). For positive starts in this range the
loop exits at 1 (`Wrap.reaches64`). This uses the separate
compiled check for **exact** arithmetic in Chapter 44.
It does not use the compiled test for 32-bit wraparound.

Consequently any 64-bit loop that avoids the exits would
stay strictly above $2^{32}$ (`Wrap.lower_limit`) and
strictly below $2^{63}$. Larger exact-orbit convergence
checks alone do not guarantee that the intermediate
numerators fit.
-/

namespace Collatz.Wrap

theorem same64 {x : Nat} (size : x ≤ 2^32) (i : Nat) :
    orbit (step 64) i x = walk i x := by
  refine safe (fun t => ?_) i
  have h := (DropScan.all_time32 size t).1
  omega

theorem reaches64 {x : Nat} (pos : 0<x) (size : x ≤ 2^32) :
    Reaches (step 64) x 1 := by
  obtain ⟨n,e⟩ := DropScan.reaches32 pos size
  exact ⟨n,(same64 size n).trans e⟩

theorem lower_limit {x : Nat} (bad : ¬ Stops 64 x) (i : Nat) :
    2^32 < orbit (step 64) i x := by
  apply Nat.lt_of_not_ge
  intro s
  apply bad
  by_cases pos : 0 < orbit (step 64) i x
  · obtain ⟨n,e⟩ := reaches64 pos s
    exact ⟨i+n, by rw [orbit_add,e]; omega⟩
  · exact ⟨i,by omega⟩

end Collatz.Wrap
