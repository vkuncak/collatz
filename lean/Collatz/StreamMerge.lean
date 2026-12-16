import Collatz.StreamSign

/-!
# How to undo the split

The total multiplier of a word depends only on its length and
rise count. Both can be read from the two parts together.
Consequently we know the sign of the whole word. That sign
tells us which part holds its first letter. Read that letter,
remove it and repeat. For the pair $(1,10)$ the signs of
the successive totals are positive, negative, negative, so we
take the first letter from the first word and the other two
from the second word.

The reconstruction (`OrderWalk.merge`) works for **any** pair
of words whose nonempty suffixes have the specified signs.
When the total is positive we cannot have run out of letters
in the positive part. When the total is negative we cannot
have run out of letters in the negative part. This is what
will allow us to mix parts taken from different words.
-/

namespace Collatz.OrderWalk

open ResidueProduct

def read : Nat → Word → Word → Word
  | 0, _, _ => []
  | n+1, u, v =>
    if up (u++v) then u.headD false :: read n u.tail v
    else v.headD false :: read n u v.tail

def merge (u v : Word) := read (u.length+v.length) u v

variable {u v w : Word}

theorem undo (w : Word) : read w.length (sides w).1 (sides w).2=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,read,← sign_perm (full (b::w))]
    cases e : up (b::w) <;> simp [sides,e,ih]

theorem lengths (w : Word) : (sides w).1.length+(sides w).2.length=w.length := by
  simpa only [List.length_append] using (full w).length_eq.symm

theorem merge_sides (w : Word) : merge (sides w).1 (sides w).2=w := by
  rw [merge,lengths,undo]

theorem read_sides {n : Nat} (len : u.length+v.length=n) (g : Pure true u) (h : Pure false v) :
    (read n u v).Perm (u++v) ∧ sides (read n u v)=(u,v) := by
  induction n generalizing u v with
  | zero =>
    have z : u=[] ∧ v=[] := by simp_all
    rw [z.1,z.2];exact ⟨List.Perm.refl _,rfl⟩
  | succ n ih =>
    rw [read]; split
    · next pos =>
      cases u with
      | nil =>
        have f := total_neg h
        simp [up,Nat.not_lt_of_ge f] at pos
      | cons b u =>
        rw [List.length_cons] at len
        obtain ⟨p,e⟩ := ih (u:=u) (v:=v) (by omega) g.2 h
        have q : (b::read n u v).Perm ((b::u)++v) := p.cons b
        refine ⟨q,?_⟩
        change sides (b::read n u v)=_
        rw [sides,e,sign_perm q,pos];rfl
    · next neg =>
      cases v with
      | nil =>
        have ne : u≠[] := by intro z;simp [z] at len
        have f := Nat.lt_of_le_of_ne (total_pos g) (no_tie ne)
        simp [up,f] at neg
      | cons b v =>
        rw [List.length_cons] at len
        obtain ⟨p,e⟩ := ih (u:=u) (v:=v) (by omega) g h.2
        have q : (b::read n u v).Perm (u++b::v) := (p.cons b).trans List.perm_middle.symm
        refine ⟨q,?_⟩
        change sides (b::read n u v)=_
        rw [sides,e,sign_perm q,Bool.eq_false_iff.mpr neg]; rfl

theorem merge_perm (g : Pure true u) (h : Pure false v) : (merge u v).Perm (u++v) :=
  (read_sides rfl g h).1

theorem sides_merge (g : Pure true u) (h : Pure false v) : sides (merge u v)=(u,v) :=
  (read_sides rfl g h).2

end Collatz.OrderWalk
