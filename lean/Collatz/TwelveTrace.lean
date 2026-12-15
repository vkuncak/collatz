import Collatz.TwelvePath
import Collatz.WidthSeven

/-!
# Why the state returns after seven steps

Phase 7 would give only odd inputs from then on.
On an odd input the shifted value $x+1$ is
multiplied by $3/2$ before reduction. Its number
of trailing zeros falls by one each time. An
infinite odd run is impossible (`Twelve.no_seven`).

So the path reaches phase 0. Its parities must
repeat $1111110$ forever (`Twelve.word`).
Suppose the actual states were periodic with some
period $p>0$. Compare a phase-0 state with its
successor seven steps later. Both return after
$p$ steps with **the same** $p$ parities. The
congruence in [Chapter 61](Chapter61.html)
determines a unique starting state (`Width.unique`).
Thus the two states agree (`Twelve.seven`).
-/

namespace Collatz.Twelve

open Gap Digit Wrap ResidueProduct

def spell : Nat → Nat → Word
  | 0, _ => []
  | p+1, k => decide (k≠6) :: spell p (advance k)

variable {a n x p : Nat}

theorem bound {k : Nat} : advance k<8 := by
  unfold advance
  split <;> omega

theorem label (h : inside a x) (m : state a x<8) (i : Nat) :
    state a (orbit (next a) i x)=orbit advance i (state a x) ∧
    state a (orbit (next a) i x)<8 := by
  induction i with
  | zero => exact ⟨rfl,m⟩
  | succ i ih =>
    have e := edge (h.after i) ih.2
    rw [orbit_succ,orbit_succ advance,e.1]
    exact ⟨congrArg advance ih.1,bound⟩

theorem word (h : inside a x) (m : state a x<8) (p : Nat) :
    parities (a+3+12+1) p x=spell p (state a x) := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih =>
    have e := edge h m
    have u : state a (next a x)<8 := e.1.symm ▸ bound
    have g := ih (x:=next a x) (h.after 1) u
    rw [e.1] at g
    rw [parities,spell,e.2]
    exact congrArg (List.cons _) g

theorem no_seven (h : inside a x) (m : state a x=7) : False := by
  have q : High a 12 x := h 0
  have l : state a x<8 := by omega
  apply no_all_odd (f:=next a) (machine_match (by omega)) q.2.2
  have fixed (i : Nat) : orbit advance i 7=7 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [orbit_succ,ih]
      rfl
  intro i _
  have v := label h l i
  have e : state a (orbit (next a) i x)=7 := by
    rw [v.1,m,fixed]
  have r := (edge (h.after i) v.2).2
  rw [e] at r
  have u : orbit (next a) i x%2=1 := beq_iff_eq.mp r
  omega

theorem zero_phase (h : inside a x) : ∃ i, state a (orbit (next a) i x)=0 := by
  obtain ⟨i,_,o⟩ := enter h
  have z : state a (orbit (next a) i x)≠7 := no_seven (h.after i)
  have table : ∀ k<7, ∃ j≤6, orbit advance j k=0 := by decide +kernel
  obtain ⟨j,_,s⟩ := table _ (show state a (orbit (next a) i x)<7 by omega)
  exact ⟨i+j,by rw [orbit_add,(label (h.after i) o j).1,s]⟩

theorem seven (h : inside a x) (s : state a x=0) (l : 0<p)
    (v : orbit (next a) p x=x) :
    orbit (next a) 7 x=x ∧ parities (a+3+12+1) 7 x=Width.seven := by
  have m : state a x<8 := by omega
  have r : state a (orbit (next a) 7 x)=0 := by
    rw [(label h m 7).1,s]
    rfl
  have g := word (h.after 7) (by omega) p
  rw [r,← s,← word h m p] at g
  have t : orbit (next a) p (orbit (next a) 7 x)=orbit (next a) 7 x := by
    rw [orbit_comm,v]
  have y {w : Nat} (a' : inside a w) : w<2^(a+3+12+1) := by
    have t : High a 12 w := a' 0
    exact Nat.lt_of_lt_of_le t.2.1 (Nat.pow_le_pow_right (by decide) (by omega))
  have q := Width.residue (B:=a+3+12) (Nat.le_refl _) v
  have f := Width.residue (B:=a+3+12) (Nat.le_refl _) t
  rw [Nat.mod_eq_of_lt (y h)] at q
  rw [Nat.mod_eq_of_lt (y (h.after 7)),g] at f
  refine ⟨Width.unique (by rwa [letters]) (y (h.after 7)) f (y h) q,?_⟩
  rw [word h m,s]
  rfl

end Collatz.Twelve
