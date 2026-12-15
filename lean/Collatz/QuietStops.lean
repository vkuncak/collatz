import Collatz.QuietCriterion
import Collatz.ScoreBridge

/-!
# What if the machine has a cycle without overflow?

There is a second way an unsigned computation might
run forever. A nontrivial exact cycle could be entirely
below $2^b$. Start at its minimum. The exact path
remains between that minimum and $2^b-1$
(`Quiet.SmallLoop`). It never drops below its start
and never shows bit $b$. It need not have large gains.

If some machine path fails to stop and there is no
cycle with overflow, follow it to a repeat. The lap
is exact, so it gives precisely this second obstruction
(`Quiet.failed_loop`). Conversely either obstruction
prevents termination (`Quiet.stop_iff`).

An independent verification of exact convergence below
$2^b$ would dispose of the second obstruction.
[Bařina's computation](related-work.html#lit-computation)
covers the relevant interval for bit 63. In Lean this
step has an **explicit interval hypothesis**
(`Quiet.with_interval`). The next section avoids the
hypothesis entirely.
-/

namespace Collatz.Quiet

open Digit Wrap Overflow

def SmallLoop (b : Nat) : Prop :=
  ∃ x>1, Periodic T x ∧ ∀ i, x ≤ walk i x ∧ walk i x<2^b

variable {b p x : Nat}

theorem failed_loop (no : ¬Wraps b) (bad : ¬Ends b) : SmallLoop b := by
  obtain ⟨r,a⟩ := least_exists bad
  obtain ⟨i,_,p,h,_,lap⟩ := early_cycle a.word
  let y := orbit (machine b) i r
  have c : Overflow.count b p y=0 :=
    Nat.eq_zero_of_not_pos (fun u => no ⟨y,p,h,lap,u⟩)
  have s := (no_loss h lap c).2
  have good : ∀ j, 1<walk j y ∧ walk j y<2^b := by
    intro j
    rw [← s j,← orbit_add]
    refine ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 1<7) a.seven)
      (a.low _),?_⟩
    cases i+j with
    | zero => exact a.word
    | succ k => rw [orbit_succ];exact lower
  have per : Periodic T y := ⟨p,h,(s p).symm.trans lap⟩
  suffices ∀ z, Periodic T z → (∀ j, 1<walk j z ∧ walk j z<2^b) → SmallLoop b from
    this y per good
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro per lim
    apply Classical.byContradiction
    intro none
    apply none
    refine ⟨z,(lim 0).1,per,fun j => ⟨?_,(lim j).2⟩⟩
    apply Nat.le_of_not_gt
    intro l
    apply none (ih _ l (per.forward j) (fun k => ?_))
    rw [walk,← orbit_add]
    exact lim _

theorem SmallLoop.bad (a : SmallLoop b) : ¬Ends b := by
  obtain ⟨x,p,_,u⟩ := a
  have sim (i : Nat) : orbit (machine b) i x=walk i x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [orbit_succ,ih,walk,orbit_succ]
      exact Nat.mod_eq_of_lt (b:=2^b) (by simpa only [walk,orbit_succ] using (u (i+1)).2)
  intro endp
  obtain ⟨i,d⟩ := endp x (Nat.lt_of_lt_of_le (u 0).2
    (Nat.pow_le_pow_right (by decide) (by omega)))
  exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le p (u i).1)
    (Nat.le_trans (Nat.le_of_eq (sim i).symm) d)

theorem SmallLoop.violates (a : SmallLoop b) : ∃ x>1, x<2^b ∧ ¬ Reaches T x 1 := by
  obtain ⟨x,p,_,u⟩ := a
  refine ⟨x,p,(u 0).2,?_⟩
  rintro ⟨i,d⟩
  exact Nat.not_le_of_gt p (Nat.le_trans (u i).1 (Nat.le_of_eq d))

theorem Wraps.bad (a : Wraps b) : ¬Ends b := by
  obtain ⟨r,p,h,lap,hit⟩ := a
  have size : r<2^b := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [← lap,orbit_succ]
    exact lower
  intro endp
  obtain ⟨t,small⟩ := endp r (Nat.lt_of_lt_of_le size
    (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨d,back⟩ := Periodic.back (show Periodic (machine b) r from ⟨p,h,lap⟩) t
  have tiny (z : Nat) (e : z≤2) (k : Nat) : orbit (machine b) k z≤2 := by
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [orbit_succ]
      refine Nat.le_trans (Nat.mod_le _ _) ?_
      unfold T
      split <;> omega
  have low : r≤2 := back ▸ tiny (orbit (machine b) t r) (Nat.le_trans small (by decide)) d
  obtain ⟨j,_,g⟩ := (hit_iff b p r).mp hit
  have m := tiny r low j
  by_cases l : b<2
  · rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · have : r=0 := by omega
      rw [this,no_at_zero] at hit
      omega
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · rw [no_at_zero] at hit
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    have z (k : Nat) : orbit (machine 1) k 0=0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [orbit_succ,ih];rfl
    exact Nat.zero_ne_one ((z k).symm.trans lap)
  have s := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤b)
  unfold T at g
  split at g <;> omega

theorem stop_iff (small : SmallError b) :
    Ends b ↔ ¬Unbounded b ∧ ¬SmallLoop b := by
  rw [← equivalence small]
  exact ⟨fun a => ⟨fun w => w.bad a,fun h => h.bad a⟩,
    fun ⟨n,c⟩ => Classical.byContradiction (fun e => c (failed_loop n e))⟩

theorem with_interval (small : SmallError b)
    (verified : ∀ x>1, x<2^b → Reaches T x 1) : Ends b ↔ ¬Unbounded b := by
  rw [stop_iff small]
  refine ⟨And.left,fun a => ⟨a,?_⟩⟩
  intro loop
  obtain ⟨x,l,h,g⟩ := loop.violates
  exact g (verified x l h)

end Collatz.Quiet
