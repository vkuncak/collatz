import Collatz.ResidueBase

/-!
# What the compiled calculation supplies

The check through $2^{20}$ (`ResidueBound.checked20`)
uses `native_decide`, so its dependencies include the
compiled evaluation. It gives two results at once.
Every positive start in the interval reaches 1 by time
329 (`ResidueBound.delay20`). Before that time the
rounded sum costs at most 723388 (`ResidueBound.cost20`).
Consequently the unrounded sum of odd reciprocals
costs less than $0.69$.

## Exercise 55.1

**Statement.** Write $C_t$ for the sum of $1/x_i$ over
the odd inputs before time $t$. Show that $C_t\le1$
if $x\le2^{32}$ and all inputs exceed 1. Use the credit
$223500/x$ when $x\ge2^{20}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Use induction on $t$. In the middle range prove the
stronger $C_t+223500/x\le1$. The part through the first
drop $y$ costs at most $447/x$. If the segment stops
before then, we are done. If the drop takes us to the
small range the total, including credit, is at most
$0.69+223947/2^{20}<1$. Otherwise
$
          \frac{447+223500}{x}\le\frac{223500}{y}
$
by $500y\le499x$. The induction hypothesis on the
remaining steps from $y$ pays for everything.
[Lean proof](results.html#r-residue-payment).

</details>
-/

namespace Collatz.ResidueBound

theorem checked20 : test (2^20) = true := by native_decide

theorem cost20 {t x : Nat} (pos : 0 < x) (s : x ≤ 2^20) (a : Before t x) :
    t ≤ 329 ∧ bill t x ≤ 723388 :=
  paid (test_out checked20 pos s) a

theorem delay20 {x : Nat} (pos : 0 < x) (s : x ≤ 2^20) :
    ∃ t ≤ 329, walk t x = 1 := by
  apply Classical.byContradiction
  intro no
  have a : Before 330 x := by
    intro i h
    have p := walk_pos pos i
    have u : walk i x ≠ 1 := fun e => no ⟨i,by omega,e⟩
    omega
  have := (cost20 pos s a).1
  omega

end Collatz.ResidueBound
