import Collatz.DigitGate
import Collatz.DigitCap

/-!
# Bit 31 on the exact shortcut

One compiled computation (`Digit.checked`) supplies the
machine estimate (`Digit.cap31`). It uses `native_decide`,
so the numerical statements below trust the compiled
evaluation. This is a **different test** from the two
earlier 32-bit checks of convergence. It does not need
either of them.

For every exact walk we have
$5h\le3t+104(H+1)$ (`Digit.odds31`).
On a nontrivial cycle of length $t$ we have the stronger
conclusion (`Digit.cycle31`)
$$
        H\ \ge\ \frac{31}{20852}\,t .
$$
Thus the bit must be set **more than once per 673 steps
on average**. For a positive start never reaching 1 the
finite bounds (`Digit.infinite31`) give the same lower
bound on the limiting inferior frequency. The term
depending on the starting bit length disappears on
division by $t$.

The first-hit search (`Digit.first31`) shows that proving
convergence for all starts with bit 31 set is equivalent
to the conjecture (`Digit.enough31`). This target has
density one half. The interest here is the visit count
and the search time. The [ternary targets](Chapter05.html)
can have much smaller density.

**Open question.** Which other individual bits have a
positive lower frequency of ones on every hypothetical
counterexample? A smaller machine with an expanding cycle
can invalidate the score hypothesis at that position.
It need not invalidate the desired conclusion.
-/

namespace Collatz.Digit

theorem checked : Wrap.tally 3 (2^29) = true := by native_decide

theorem cap31 : Cap 31 5 3 104 := fun _ lo t => Wrap.machine_bound checked lo t

theorem odds31 (t x : Nat) :
    5*oddCount t x ≤ 3*t + 104*(hits 31 T t x+1) := by
  rw [← exact_count]
  exact transfer (by decide) (exact_match 31) cap31 t x

theorem cycle31 {x t : Nat} (c : NontrivialCycle x) (lap : walk t x = x) :
    31*t ≤ 20852*hits 31 T t x :=
  on_cycle (by decide) cap31 c lap

theorem infinite31 {x k : Nat} (pos : 0 < x)
    (size : x < 2^(k+20)) (bad : ¬ Reaches T x 1) (t : Nat) :
    62*t ≤ 41704*(hits 31 T t x+1)+1265*k :=
  visits (by decide) cap31 pos size bad t

theorem descent31 {x : Nat} (pos : 0 < x) :
    (∃ i < 673, target 31 (walk i x)) ∨ walk 673 x < x :=
  descent (by decide) cap31 pos

theorem first31 (x : Nat) :
    first 31 x ≤ limit x ∧ target 31 (walk (first 31 x) x) ∧
      ∀ i < first 31 x, ¬ target 31 (walk i x) :=
  search_ok (by decide) cap31 x

theorem enough31 :
    CollatzConjecture ↔ ∀ x, 0 < x → bit 31 x = 1 → Reaches T x 1 := by
  rw [← reduction (by decide) cap31]
  exact ⟨fun h x p => (reaches_one_iff _).mp (h x p),
    fun h x p => (reaches_one_iff _).mpr (h x p)⟩

end Collatz.Digit
