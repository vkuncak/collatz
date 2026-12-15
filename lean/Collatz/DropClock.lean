import Collatz.FirstBand

/-!
# Chapter overview

What can a search over finitely many times tell us about **all**
later times? Take the shortcut map (`T`). In this chapter we will
prove the following facts about every positive start through
$2^{32}=4\,294\,967\,296$.

* Each reaches 1. A start above 1 drops below itself within
  **447** steps. One start needs all 447.
* The largest value reached at **any** time is
  $H=3\,562\,942\,561\,397\,226\,080$.
  The first arrival takes **189** steps.
* All trajectories from this interval that reach $H$ share the
  last 189 steps. The **smallest** successful start needs 197.

The last section (`DropScan.checked32`) uses one `native_decide`
computation. We will see what it certifies, what Lean proves
independently of that computation and why the
[kernel proof through $2^{22}$](results.html#r-verify)
is still useful. Neither proof assumes the much larger external
verification reported by [Bařina](related-work.html#lit-computation).

-/

/-!
# One column or one time per row?

Recall the maximum $M(k,t)$ at exactly $t$ steps (`WordGrowth.M`).
If $M(k,t)<2^{k-1}$, the entire $k$-bit band has dropped
by that date (`DropScan.column_drop`). We can ask less.
For a deadline $D$ let each start $x>1$ choose its own
$j\le D$ with $T^j(x)<x$ (`DropScan.Deadline`).
Once every row has such a date, strong induction gives
convergence. A statement about almost every row would still
leave room for a least exception.

This also shows which starts a computation of the highest
peak must examine. Every entry after the drop recurs on a
smaller row at an earlier date. For example,
$T^7(7)=5$. Any value reached from 7 at time $7+s$
was reached from 5 at time $s$.
-/

namespace Collatz.DropScan

open FirstRows WordComparison WordGrowth

variable {x N D k t i : Nat}

def Deadline (N D : Nat) : Prop :=
  ∀ x, 1 < x → x ≤ N → ∃ j ≤ D, walk j x < x

def Returns (N D : Nat) : Prop :=
  ∀ x, x < N → ∃ j, 0 < j ∧ j ≤ D ∧ walk j x < N

theorem Deadline.reaches (h : Deadline N D) (hx : 0 < x) (size : x ≤ N) :
    Reaches T x 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 1
    · exact ⟨0,e⟩
    obtain ⟨j,_,u⟩ := h x (by omega) size
    exact Reaches.trans (show Reaches T x (walk j x) from ⟨j,rfl⟩)
      (ih _ u (walk_pos hx _) (by omega))

theorem Deadline.returns (h : Deadline N D) (large : 2 < N) :
    Returns N D := by
  obtain ⟨d,l,u⟩ := h 2 (by decide) (by omega)
  have pos : 0 < D := by
    cases d
    · exact False.elim (Nat.lt_irrefl 2 u)
    · omega
  intro x hx
  by_cases e : 1 < x
  · obtain ⟨j,a,b⟩ := h x e (by omega)
    refine ⟨j,?_,a,Nat.lt_trans b hx⟩
    cases j
    · exact False.elim (Nat.lt_irrefl x b)
    · omega
  refine ⟨1,by decide,pos,?_⟩
  rcases (show x = 0 ∨ x = 1 by omega) with h|h
  · subst x; exact Nat.lt_trans (show 0 < 2 by decide) large
  · subst x; exact large

/-!
# When the table stops finding new values

Change from the inclusive search interval to the table $0\le x<N$.
To stop finding new heights it is enough that every row
**returns to the table** at a positive time by $D$
(`DropScan.Returns`). The returning value can be bigger than the
source. This is a useful distinction from descent.

Indeed the first arrival at any height (`FirstRows.First`)
must stay outside the table after leaving it. A return at
step $j$ gives a way to save $j$ steps. Thus no height is new
at or after $D$. All later columns have zero width in the sense
of [Chapter 13](Chapter13.html). For $N=2^k$ the running maximum
(`WordComparison.runningMax`) is final by $D-1$. The individual
values $M(k,t)$ can still change.

## Exercise 44.1

**Statement.** Why can we use this argument for $N>2$ even
though neither 0 nor 1 has a strict drop?

<details class="proof" markdown="1">
<summary>Solution</summary>

Both return to the starting interval in one step, since
$T(0)=0$ and $T(1)=2$. The drop of 2 ensures the common
deadline is at least one. See `DropScan.Deadline.returns`.

</details>
-/

theorem Returns.early (h : Returns N D) (first : First T N i x) : i < D := by
  obtain ⟨j,p,l,u⟩ := h x first.1
  have : j > i := Nat.lt_of_not_ge fun a => Nat.not_lt_of_ge ((first.prefix a).outside p) u
  omega

theorem Returns.closed (h : Returns N D) (l : D ≤ t) :
    width T N t = 0 := by
  have e : rows T N t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y u
    exact Nat.not_lt_of_ge l (h.early (mem_rows.mp u))
  rw [width,e]
  rfl

theorem Returns.stable (h : Returns (2^k) D) (hk : 0 < k) (l : D ≤ t+1) :
    runningMax k t = runningMax k (D-1) := by
  refine Nat.le_antisymm ((maximum_iff hk t).mpr ?_) (running_mono hk (by omega))
  intro y m
  obtain ⟨i,_,a⟩ := mem_seen.mp m
  obtain ⟨x,v,_⟩ := mem_layer.mp a
  have := h.early v
  exact (maximum_iff hk (D-1)).mp (Nat.le_refl _) y (mem_seen.mpr ⟨i,by omega,a⟩)

theorem column_drop (hk : 0 < k) (h : M k t < 2^(k-1)) (size : bits k x) :
    walk t x < x :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt ((maximum hk t).2 x size) h) size.1

end Collatz.DropScan
