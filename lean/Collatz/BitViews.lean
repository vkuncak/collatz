import Collatz.BitRows

/-!
# Testing many rows together

Build a small graph. Include **all three** possible
successors from the preceding section. This may
admit extra walks. We only use the implication from
an actual trajectory to a graph walk. If a graph walk
is impossible, so is the trajectory.

A choice of rows (`Gap.View`) specifies their range,
which rows we keep, and how to treat a large odd
output. In this chapter we keep the output unchanged
and discard a row that is too large. In the unsigned
version, we first bring it back into range by a remainder.

Initially mark every allowed row. For the next round
keep a mark if at least one successor was marked
in the previous round. After $n$ rounds the marks are
exactly the rows admitting $n$ steps in the graph
(`Gap.View.reaches`). A table of Boolean values
(`Gap.View.table`) implements the update. Only two
successive tables need to be live at any one time
(`Gap.View.correct`).
-/

namespace Collatz.Gap

structure View where
  size : Nat
  keep : Nat → Bool
  out : Nat → Nat

def View.valid (V : View) (u : Nat) : Bool :=
  u<V.size && V.keep u

def View.reaches (V : View) : Nat → Nat → Bool
  | 0, u => V.valid u
  | n+1, u => V.valid u &&
    (V.reaches n (u/2) || V.reaches n (V.out (3*u/2)) ||
     V.reaches n (V.out (3*u/2+1)))

def look (A : Array Bool) (u : Nat) : Bool := A[u]?.getD false

def View.table (V : View) : Nat → Array Bool
  | 0 => Array.ofFn (fun u : Fin V.size => V.valid u.val)
  | n+1 =>
    let A := V.table n
    Array.ofFn fun i : Fin V.size =>
      let u := i.val
      V.valid u && (look A (u/2) || look A (V.out (3*u/2)) ||
        look A (V.out (3*u/2+1)))

theorem View.valid_of {V : View} {n u : Nat} (h : V.reaches n u=true) :
    V.valid u=true := by
  cases n with
  | zero => exact h
  | succ n => exact (Bool.and_eq_true _ _ |>.mp h).1

theorem View.correct (V : View) (n u : Nat) : look (V.table n) u=V.reaches n u := by
  have get {u : Nat} {f : Fin V.size → Bool} (h : u<V.size) :
      look (Array.ofFn f) u = f ⟨u,h⟩ := by
    simp [look,h]
  induction n generalizing u with
  | zero =>
    by_cases h : u<V.size
    · rw [table,get h,reaches]
    simp [look,table,h,reaches,valid]
  | succ n ih =>
    by_cases h : u<V.size
    · rw [table,reaches]
      dsimp only
      rw [get h]
      simp only [ih]
    simp [look,table,h,reaches,valid]

theorem View.extend {V : View} {u v n : Nat} (a : V.valid u=true)
    (h : V.reaches n v=true)
    (e : v=u/2 ∨ v=V.out (3*u/2) ∨ v=V.out (3*u/2+1)) :
    V.reaches (n+1) u=true := by
  rcases e with rfl|rfl|rfl <;> simp [reaches,a,h]

end Collatz.Gap
