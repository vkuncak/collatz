import Collatz.StreamCalendar

/-!
# Winners at one height

For a fixed height $y$, consider all ordinary winning
paths ending there. Each is best at its own deadline.
At equal dates they must be identical. Ordered by date,
they have strictly increasing rise counts **and**
multipliers. Otherwise the earlier visit would defeat
the later one. At equal rise counts and unequal times,
the shorter visit necessarily has a better multiplier.

Fix a winning path reaching $y$ at $d$ with $h$ rises.
Testing $r$ extra rises fails just when another ordinary
winner at $y$ has rise count in $(h,h+r]$. That
winner may have been found in the ordinary table at a
different date. This is why we can use the same data
for many allowances.
-/

namespace Collatz.Credit

open Multiplier

def Visit (y a s v : Nat) :=
  walk s v=y ∧ oddCount s v=a ∧ ¬Loss v s

def Marked (y a : Nat) := ∃ s v, Visit y a s v

variable {d s x v h a y r : Nat}

theorem Visit.equal (p : Visit y h d x) (q : Visit y h s v) : d=s ∧ x=v := by
  obtain ⟨e,k,b⟩ := p
  obtain ⟨f,m,c⟩ := q
  have ⟨l,_⟩ := unique_word b c (k.trans m.symm) (by rw [e,f,k,m])
  subst s
  exact ⟨rfl,one_per_height b c (e.trans f.symm)⟩

theorem Visit.order (p : Visit y h d x) (q : Visit y a s v) : h<a ↔ d<s := by
  have z := p.1.trans q.1.symm
  constructor
  · intro l
    rcases Nat.lt_trichotomy d s with b|b|b
    · exact b
    · subst s
      have e := one_per_height p.2.2 q.2.2 z
      rw [← p.2.1,← q.2.1,e] at l
      omega
    have w := later_rises b p.2.2 z.symm
    rw [p.2.1,q.2.1] at w
    omega
  intro b
  rw [← p.2.1,← q.2.1]
  exact later_rises b q.2.2 z

theorem Visit.beats (p : Visit y h d x) (q : Visit y a s v) (l : h<a) :
    3^h*2^s < 3^a*2^d := by
  have t := (p.order q).mp l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt t)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have b : 3^h*2^(d+i)≤3^(h+j)*2^d := by
    rw [← q.2.1,← p.2.1]
    exact Nat.le_of_not_gt fun f => q.2.2 ((loss_iff_deadline ..).mpr
      ⟨x,d,Nat.le_of_lt t,p.1.trans q.1.symm,Or.inl f⟩)
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,Nat.mul_right_comm (3^h) (3^j)] at b ⊢
  have pos := Nat.mul_pos (Nat.pow_pos (n:=h) (by decide : 0<3)) (Nat.two_pow_pos d)
  exact Nat.mul_lt_mul_of_pos_left
    (strict_ratio (by omega) (Nat.le_of_mul_le_mul_left b pos)) pos

theorem Visit.loses (p : Visit y h d x) (r : Nat) : byRises d r x ↔
    ∃ a, h<a ∧ a≤h+r ∧ Marked y a := by
  constructor
  · intro z
    obtain ⟨u,t,e,_,b,l,m,_⟩ := improved p.2.2 z
    rw [p.2.1] at l m
    exact ⟨_,l,m,t,u,e.trans p.1,rfl,b⟩
  rintro ⟨a,l,m,s,v,q⟩
  refine ⟨v,s,by rw [p.2.1,q.2.1];exact m,q.1.trans p.1.symm,Or.inl ?_⟩
  rw [p.2.1,q.2.1]
  exact p.beats q l

end Collatz.Credit
