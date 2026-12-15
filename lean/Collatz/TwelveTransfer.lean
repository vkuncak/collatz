import Collatz.TwelveEquality

/-!
# Changing the start of a lap

If two machines return with the same $p$ letters,
every finite initial string of parities agrees,
by repeating and truncating. The same holds after
moving both starts forward by $i$ steps
(`Twelve.shifts`).

Whenever one returns at time $n$ the second
also returns. Its next $p$ letters have returned
to their original order, so uniqueness applies
again (`Twelve.same_return`). This lets us change
both the starting phase and the number of times
a cycle is repeated without changing the set of
widths that admit it (`Twelve.exchange`).
-/

namespace Collatz.Twelve

open Digit Wrap Overflow

variable {B D p x y : Nat}

theorem extend (h : orbit (machine B) p x=x) (r : orbit (machine D) p y=y) (l : 0<p)
    (w : parities (B+1) p x=parities (D+1) p y) (n : Nat) :
    parities (B+1) n x=parities (D+1) n y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases s : n≤p
    · obtain ⟨f,e⟩ := Nat.exists_eq_add_of_le s
      rw [e,parities_add,parities_add] at w
      exact (List.append_inj w (by rw [letters,letters])).1
    obtain ⟨f,e⟩ := Nat.exists_eq_add_of_le (by omega : p≤n)
    rw [e,parities_add,parities_add,h,r,w,ih f (by omega)]

theorem shifts (h : orbit (machine B) p x=x) (r : orbit (machine D) p y=y) (l : 0<p)
    (w : parities (B+1) p x=parities (D+1) p y) (i n : Nat) :
    parities (B+1) n (orbit (machine B) i x)=
    parities (D+1) n (orbit (machine D) i y) := by
  have a := extend h r l w (i+n)
  rw [parities_add,parities_add] at a
  exact (List.append_inj a (by rw [letters,letters])).2

theorem same_return (h : orbit (machine B) p x=x) (r : orbit (machine D) p y=y) (l : 0<p)
    (w : parities (B+1) p x=parities (D+1) p y) {n : Nat}
    (u : orbit (machine B) n x=x) : orbit (machine D) n y=y := by
  have t := shifts h r l w n p
  rw [u,w] at t
  have f := (rotated r n).1
  have small {a : Nat} (e : orbit (machine D) p a=a) : a<2^(D+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    rw [← e,orbit_succ]
    exact Nat.lt_of_lt_of_le (Wrap.lower (w:=D+1))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have b := Width.residue (Nat.le_refl D) r
  have c := Width.residue (Nat.le_refl D) f
  rw [Nat.mod_eq_of_lt (small r),t] at b
  rw [Nat.mod_eq_of_lt (small f)] at c
  exact Width.unique (by rwa [letters]) (small f) c (small r) b

theorem copy (h : orbit (machine B) p x=x) (l : 0<p) {i n : Nat}
    (j : orbit (machine B) n (orbit (machine B) i x)=orbit (machine B) i x)
    (d : Width.Lap D (parities (B+1) p x)) :
    Width.Lap D (parities (B+1) n (orbit (machine B) i x)) := by
  obtain ⟨y,r,w⟩ := d
  rw [letters] at r w
  have t := shifts h r l w.symm i n
  refine ⟨orbit (machine D) i y,?_,by rw [letters,t]⟩
  rw [letters]
  exact same_return (rotated h i).1 (rotated r i).1 l (shifts h r l w.symm i p) j

theorem exchange (h : orbit (machine B) p x=x) (l : 0<p) {i n : Nat} (v : 0<n)
    (j : orbit (machine B) n (orbit (machine B) i x)=orbit (machine B) i x) :
    Width.Lap D (parities (B+1) p x) ↔
      Width.Lap D (parities (B+1) n (orbit (machine B) i x)) := by
  obtain ⟨k,g⟩ := (show Periodic (machine B) x from ⟨p,l,h⟩).back i
  refine ⟨copy h l j,fun d => ?_⟩
  have a := copy j v (i:=k) (n:=p) (by rwa [g]) d
  rwa [g] at a

end Collatz.Twelve
