import Collatz.TwelveTest

/-!
# From rows to real steps

Suppose the trajectory remains in the specified
interval with the bit clear forever (`Twelve.inside`).
For each unclassified step the actual next row is
one of the arrows. Reading backwards from the end
of any finite path certifies that each earlier row
has the required number of steps available.

The first computation forces entry into the list
by time 29 (`Twelve.enter`). At each later step
the true next state always admits at least 23
more steps. The second computation now forces
its label and the actual input parity (`Twelve.edge`).
-/

namespace Collatz.Twelve

open Gap Digit Wrap

abbrev state (a x : Nat) := mark (row a x)
abbrev next (a : Nat) := program a 12

def inside (a x : Nat) : Prop := ∀ i, High a 12 (orbit (next a) i x)

variable {a n x : Nat}

theorem inside.after (h : inside a x) (i : Nat) : inside a (orbit (next a) i x) := by
  intro k
  rw [← orbit_add]
  exact h _

theorem absent (h : inside a x)
    (m : ∀ i≤n, 8≤state a (orbit (next a) i x)) :
    away.reaches n (row a x)=true := by
  have v (y : Nat) (w : High a 12 y) (g : 8≤state a y) : away.valid (row a y)=true := by
    change (_ && (_ && decide (8≤mark (row a y))))=true
    rw [decide_eq_true g,Bool.and_true]
    exact row_iff.mp w
  induction n generalizing x with
  | zero => exact v x (h 0) (m 0 (by omega))
  | succ n ih =>
    have u : inside a (next a x) := h.after 1
    have w : High a 12 x := h 0
    have f : ∀ i≤n, 8≤state a (orbit (next a) i (next a x)) :=
      fun i k => m (i+1) (by omega)
    have r := ih u f
    apply View.extend (v x w (m 0 (by omega))) r
    by_cases p : x%2=0
    · exact .inl (even_row w.2.1 p)
    rw [next,upper]
    rcases triple (a:=a) p with e|e
    · exact .inr (.inl (by rw [e];rfl))
    exact .inr (.inr (by rw [e];rfl))

theorem enter (h : inside a x) : ∃ i≤29, state a (orbit (next a) i x)<8 := by
  apply Classical.byContradiction
  intro m
  exact ends checked (absent h fun i l => Nat.le_of_not_gt fun f => m ⟨i,l,f⟩)

theorem edge (h : inside a x) (m : state a x<8) :
    state a (next a x)=advance (state a x) ∧
    (x%2==1)=decide (state a x≠6) := by
  have w : High a 12 x := h 0
  have s : row a x<32768 := (active_iff.mp (row_iff.mp w)).2.1
  have r : live 12 23 (row a (next a x))=true := path (fun i _ => h (i+1))
  refine progress checked s m r ?_
  by_cases p : x%2=0
  · exact .inl ⟨by simp [p],even_row w.2.1 p⟩
  refine .inr ⟨beq_iff_eq.mpr (by omega),?_⟩
  rw [next,upper]
  rcases triple (a:=a) p with e|e
  · exact .inl (by rw [e];rfl)
  exact .inr (by rw [e];rfl)

end Collatz.Twelve
