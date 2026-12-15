import Collatz.LapProjection
import Collatz.WidthCompare
import Collatz.QuietStops

/-!
# The smaller lap has the same least period

The smaller path repeats whenever the larger one
does. For the converse suppose the smaller path
returns at time $n$. Then the next $p$ parities on
the larger path repeat its first $p$ parities. For
the given width that word specifies at most one
starting point of a lap by [Chapter 61](Chapter61.html).
The larger path has returned as well (`Five.returns`).

A terminating width $b+1$ therefore gives a
mandatory position $b$ on **every** larger wrapping
cycle (`Five.required`). More generally one can test
the lap words of a smaller machine against a larger
width without allowing any increase of their periods.
-/

namespace Collatz.Five

open Digit Wrap Overflow

variable {b B p x t : Nat}

theorem same_word (h : orbit (machine B) p x=x) (l : 0<p) (u : b<B)
    (m : missing b B p x) (n i : Nat) :
    parities (b+1) n (orbit (machine b) i (x%2^(b+1))) =
    parities (B+1) n (orbit (machine B) i x) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have w : orbit (machine b) i (x%2^(b+1))%2=orbit (machine B) i x%2 := by
      rw [projected h l u m,parity (by omega)]
    rw [parities,parities,w]
    have g := ih (i+1)
    rw [orbit_succ,orbit_succ] at g
    exact congrArg (List.cons _) g

theorem returns (h : orbit (machine B) p x=x) (l : 0<p) (u : b<B)
    (m : missing b B p x) (n : Nat) :
    orbit (machine b) n (x%2^(b+1))=x%2^(b+1) ↔ orbit (machine B) n x=x := by
  refine ⟨fun r => ?_,fun g => by rw [projected h l u m,g]⟩
  have s {y : Nat} (k : orbit (machine B) p y=y) : y<2^(B+1) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    rw [← k,orbit_succ]
    exact Nat.lt_of_lt_of_le (Wrap.lower (w:=B+1))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have v := same_word h l u m p n
  have q := same_word h l u m p 0
  rw [r] at v
  rw [orbit,orbit] at q
  have g : orbit (machine B) p (orbit (machine B) n x)=orbit (machine B) n x := by
    rw [orbit_comm,h]
  have a := Width.residue (Nat.le_refl B) h
  have c := Width.residue (Nat.le_refl B) g
  rw [Nat.mod_eq_of_lt (s h)] at a
  rw [Nat.mod_eq_of_lt (s g),← v,q] at c
  exact Width.unique (by rwa [letters]) (s g) c (s h) a

theorem required (h : orbit (machine B) p x=x) (l : 0<p) (u : b<B)
    (hit : 0<count B p x) (done : Ends b) : ∃ i<p, bit b (orbit (machine B) i x)=1 := by
  apply Classical.byContradiction
  intro a
  have m : missing b B p x := by
    intro i g
    have e : bit b (orbit (machine B) i x)≠1 := fun r => a ⟨i,g,r⟩
    unfold bit at *
    omega
  have v : Quiet.Wraps b := ⟨_,p,l,projects_wrap h l u m hit⟩
  exact v.bad done

end Collatz.Five
