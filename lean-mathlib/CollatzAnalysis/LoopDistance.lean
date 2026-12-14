import CollatzAnalysis.DroppedPowers
import Collatz.PairedCarries

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Between two different repeatable states

For a path leaving a loop, track two accumulated sums of
drops. The difference is exactly the carry minus the value
at which the current state could repeat. Another loop forces
equality of the sums. The arithmetic of their normalized
values now gives a gap of four in the smaller digit.
-/

def deficit (s : PairState) : ℚ := (s.q:ℚ) - (Fibers.offset s.a s.b:ℚ)

def increment (a c : ℕ) (X : ℚ) : ℚ := decay*(X+(2^a-2^c))

theorem deficit_step {s t : PairState} (m : Move s t) {X Y : ℚ}
    (e : deficit s=X-Y) :
    deficit t = increment s.a t.a X - increment s.b t.b Y := by
  have z := congrArg (fun z : ℤ => (z:ℚ)) m.2.2
  unfold Fibers.num Fibers.offset at z
  unfold deficit Fibers.offset at e ⊢
  unfold increment decay
  push_cast at e z ⊢
  linarith

theorem deficit_zero {s : PairState} (l : Loops s) : deficit s = 0 := by
  rw [deficit,show s.q=Fibers.offset s.a s.b from l,sub_self]

theorem accumulated {s t : PairState} (l : Loops s) (r : Travels s t) :
    ∃ X Y, Dropped s.a t.a X ∧ Dropped s.b t.b Y ∧ deficit t=X-Y := by
  induction r with
  | stay => exact ⟨0,0,.empty,.empty,by rw [deficit_zero l,sub_self]⟩
  | step _ m ih =>
    obtain ⟨X,Y,p,q,e⟩ := ih
    exact ⟨_,_,dropped_step p m.1,dropped_step q m.2.1,deficit_step m e⟩

theorem loop_separation {s t : PairState} (r : Travels s t)
    (ls : Loops s) (lt : Loops t) (ns : s.q≠0) (nt : t.q≠0) (ne : s≠t) :
    floorDigit t+4 ≤ floorDigit s := by
  obtain ⟨X,Y,p,q,e⟩ := accumulated ls r
  rw [deficit_zero lt] at e
  rcases dropped_min p q (unequal_loop ns ls) (unequal_loop nt lt)
      (sub_eq_zero.mp e.symm) with ⟨a,b⟩|z
  · have v : s.q=t.q := by
      unfold Loops at ls lt
      rw [ls,lt,a,b]
    apply (ne _).elim
    cases s
    cases t
    simp_all
  · exact z

def room (s : PairState) (k : ℕ) : Prop :=
  ∀ t, Travels s t → Loops t → floorDigit t < 4*k

theorem room_first {d b q} (lt : b<d) (m : Move ⟨d,d,0⟩ ⟨d,b,q⟩) :
    room ⟨d,b,q⟩ ((d-2)/4+1) := by
  intro t r
  have ub : t.b ≤ b := by
    induction r with
    | stay => exact le_rfl
    | step _ p ih => exact p.2.1.trans ih
  intro _
  have h := (first_move lt m).1
  unfold floorDigit
  omega

theorem room_move {s t : PairState} {k : ℕ} (m : Move s t) (p : room s k) :
    room t k :=
  fun v r l => p v (travels_then (.step .stay m) r) l

theorem room_pos {s : PairState} {k : ℕ} (l : Loops s) (p : room s k) : 0<k := by
  have := p s .stay l
  omega

theorem room_spent {s t : PairState} {d k : ℕ} (h : bounded d s)
    (a : aligned s) (n : s.q≠0) (l : Loops s) (m : Move s t) (e : s≠t)
    (p : room s k) : room t (k-1) := by
  intro v r z
  have q := (travels_then (.step .stay m) r)
  have u := (travels_different a n q).2
  have w : s≠v := by
    have lt := move_rank h m e
    have le := travels_rank (move_bound h m) r
    intro f
    subst v
    omega
  have := loop_separation q l z n u w
  have := p s .stay l
  omega

end

end CollatzAnalysis.Collisions
