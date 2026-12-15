import Collatz.FiveTraces

/-!
# Checking that the list suffices

For each $b$ from 0 to 15 consider all starts
$r<2^b$. Stop the search at the first of two events.

* The orbit reaches one of the listed states at its
  own width.
* Its state is zero, or is at most two with $b\ge2$
  (`Five.low`). In that case the machine follows the
  exact orbit of this tiny number forever.

The search (`Five.visit`) needs 65,535 starts in
total. We allow 110 steps for $b\le12$ and 140
otherwise. All five listed states are in the first
group, so each listed arrival has 90 more steps
available in a window of 200 steps
(`Five.arrives`).
-/

namespace Collatz.Five

open Digit Wrap

def low (b r : Nat) : Prop := r=0 ∨ 2≤b ∧ r≤2

instance (b r : Nat) : Decidable (low b r) := by unfold low;infer_instance

def limit (b : Nat) := if b≤12 then 110 else 140

def visit (b : Nat) : Nat → Nat → Bool
  | 0, x => decide (low b x ∨ listed b x)
  | t+1, x => decide (low b x ∨ listed b x) || visit b t (step (b+1) x)

def pass : Bool := (List.range 16).all fun b =>
  (List.range (2^b)).all fun x => visit b (limit b) x

variable {b r n : Nat}

theorem found (a : visit b n r=true) :
    ∃ i≤n, let u := orbit (step (b+1)) i r
           low b u ∨ listed b u := by
  induction n generalizing r with
  | zero => exact ⟨0,Nat.le_refl _,of_decide_eq_true a⟩
  | succ n ih =>
    rw [visit,Bool.or_eq_true] at a
    rcases a with h|h
    · exact ⟨0,by omega,of_decide_eq_true h⟩
    obtain ⟨i,l,v⟩ := ih h
    exact ⟨i+1,by omega,v⟩

theorem arrives (ok : pass=true) (p : b<16) (s : r<2^b) :
    ∃ i≤140, let u := orbit (step (b+1)) i r
             low b u ∨ i≤110 ∧ listed b u := by
  have q := List.all_eq_true.mp ok b (List.mem_range.mpr p)
  obtain ⟨i,l,a⟩ := found (List.all_eq_true.mp q r (List.mem_range.mpr s))
  unfold limit at l
  refine ⟨i,by split at l <;> omega,?_⟩
  rcases a with h|h
  · exact .inl h
  exact .inr ⟨by unfold listed at h;split at l <;> omega,h⟩

end Collatz.Five
