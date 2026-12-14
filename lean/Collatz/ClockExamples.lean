import Collatz.TerminalOrder

/-!
# How much agreement do the two clocks really give?

We can check individual bands without any residue estimate.
With five bits the compressed maximum (`FallClock.dMax`) first
becomes 1 at tick 29. The latest times just before ticks 28
and 29 are 68 and 69. A single start, 27, maximizes the fall
count and the excess of rises over falls. Its first arrival at
time 70 is the latest in the band.

Does the existence of such a common winner follow just from
using an interval whose upper end is twice its lower end?
Try the integers from 325 through 649. We will certify that the
answer is no by finding the first arrival on every row.

The search (`FallClock.arrival`) returns a time only if the
orbit actually visits 1 within the supplied allowance.
All numerical checks in this lesson use kernel reduction.
-/

namespace Collatz.FallClock

open WordGrowth

/-- Return the least time up to the allowance at which the trajectory reaches one. -/
def arrival : Nat → Nat → Option Nat
  | 0, x => if x = 1 then some 0 else none
  | n+1, x => if x = 1 then some 0 else (arrival n (T x)).map Nat.succ

theorem arrival_spec {n x t : Nat} (found : arrival n x = some t) :
    FirstOne x t := by
  induction n generalizing x t with
  | zero =>
    simp [arrival] at found
    obtain ⟨rfl,rfl⟩ := found
    exact ⟨rfl,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    rw [arrival] at found
    split at found
    · rename_i e
      cases found
      exact ⟨e,fun _ h => False.elim (by omega)⟩
    rename_i no
    cases h : arrival n (T x) with
    | none => simp [h] at found
    | some u =>
      rw [h] at found
      cases found
      have a := ih h
      refine ⟨a.1,?_⟩
      intro j l
      cases j with
      | zero => exact no
      | succ j => exact a.2 j (by omega)

theorem terminal_five :
    dMax 5 29 = 1 ∧ dMax 5 28 = 2 ∧ latest 5 27 = 68 ∧ latest 5 28 = 69 ∧
    FirstOne 27 70 ∧ falls 70 27 = 29 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    arrival_spec (n:=70) (by decide +kernel), by decide +kernel⟩

theorem five_latest : ∀ x t, bits 5 x → FirstOne x t → t ≤ 70 := by
  intro x t sx h
  have := two_more (b:=27) (by decide) terminal_five.1 sx h
  have := terminal_five.2.2.1
  omega

/-!
## Two incompatible winners

On $[325,650)$ the maxima of $t$, $e$ and $a=t-2e$ are
92, 40 and 13. The start 649 gives $t=92$ and $e=40$.
The start 327 gives $t=91$ and $e=39$, hence $a=13$.
Maximizing the two terms in $2e+a$ separately predicts 93.
So nobody maximizes both. Both displayed starts have 52
rises, precisely the tie allowed by the ordering argument.

**Open question** Does every convergent band of $k$-bit
starts have a common maximizer of the two counts $e$ and
$a$? The example changes the endpoints of the interval.
-/

private def fits (x : Nat) : Bool :=
  match arrival 92 x with
  | none => false
  | some t => decide (t ≤ 92 ∧ falls t x ≤ 40 ∧ t ≤ 2*falls t x+13)

private theorem checked : ∀ x < 650, 325 ≤ x → fits x = true := by
  decide +kernel

theorem separated_maxima :
    FirstOne 649 92 ∧ falls 92 649 = 40 ∧ FirstOne 327 91 ∧ falls 91 327 = 39 ∧
    ∀ x, 325 ≤ x → x < 650 →
      ∃ t, FirstOne x t ∧ t ≤ 92 ∧ falls t x ≤ 40 ∧ t ≤ 2*falls t x+13 := by
  refine ⟨arrival_spec (n:=92) (by decide +kernel), by decide +kernel,
    arrival_spec (n:=92) (by decide +kernel), by decide +kernel,?_⟩
  intro x lo hi
  have ok := checked _ hi lo
  unfold fits at ok
  cases h : arrival 92 x with
  | none => simp [h] at ok
  | some t =>
    rw [h] at ok
    exact ⟨t,arrival_spec h,of_decide_eq_true ok⟩

end Collatz.FallClock
