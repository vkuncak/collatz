import Collatz.StreamRecordGap

/-!
# Counting first changes by reading incoming edges

Suppose $v<2^s$ wins at $s>0$. Look up its previous
occupied node. Write $(d,x)$ for that visit at the
same target, and $(i,j)$ for the differences. Then
$x<2^d3^j$ and $x$ represents a change between rise
allowances $j-1$ and $j$ at date $d$. The difference
$i-j$ tells us the slot in our list of possible lag pairs.

Conversely, take one such change. It determines a unique
new winning path with $s=d+i$. In particular **one
ordinary winner accounts for exactly one removal** from
the growing tables. This is a statement about a removal
at the instant when its last ternary digit is exposed.
All its further lifts in larger tables are already gone.
-/

namespace Collatz.Credit

open Multiplier

def Notice (s k x : Nat) :=
  (slot k).1≤s ∧ Change (s-(slot k).1) ((slot k).2-1) x

def Produces (s k x v : Nat) :=
  Edge (s-(slot k).1) x s v ∧
    oddCount s v=oddCount (s-(slot k).1) x+(slot k).2

variable {s k x v u z w : Nat}

theorem Notice.occurs (p : Notice s k x) : ∃ v, Produces s k x v ∧ v<2^s := by
  obtain ⟨c,v,g,h,b,t⟩ := p.2.child
  have j := (slot_ok k).1
  rw [Nat.sub_add_cancel j.1] at g b
  have e := g.unique j
  have a : s-(slot k).1+(c+1)=s := by rw [e,Nat.sub_add_cancel p.1]
  rw [a] at h b t
  exact ⟨v,⟨h,b⟩,t⟩

theorem Produces.unique (p : Produces s k x v) (q : Produces s k x u) : v=u :=
  one_per_height p.1.2.1 q.1.2.1 (p.1.1.1.symm.trans q.1.1.1)

theorem from_winner (p : ¬Loss v s) (b : v<2^s) (z : 0<s) :
    ∃ k x, Notice s k x ∧ Produces s k x v := by
  obtain ⟨d,x,h⟩ := previous p z
  obtain ⟨r,g,a⟩ := h.cell b
  have l := h.later
  have f : s=d+(s-d-1+1) := by omega
  have m : Calendar (s-d-1+1) (r+1) := by
    apply Edge.date (x:=x) (d:=d) (v:=v) <;> rwa [← f]
  refine ⟨(s-d-1+1)-(r+1),x,?_⟩
  simp only [Notice,Produces,m.is_slot,Nat.add_sub_cancel,show s-(s-d-1+1)=d by omega]
  exact ⟨⟨by omega,g⟩,h,a⟩

theorem origin (p : Notice s k x) (q : Notice s z w)
    (a : Produces s k x v) (b : Produces s z w v) : k=z ∧ x=w := by
  obtain ⟨g,e⟩ := a.1.unique b.1
  subst w
  have i := p.1
  have j := q.1
  have l := (slot_ok k).2
  have m := (slot_ok z).2
  have f := a.2
  rw [g] at f
  have := b.2
  exact ⟨by omega,rfl⟩

theorem Notice.range (p : Notice s k x) : k<s := by
  have := (slot_ok k).2
  have := (slot_ok k).1.1
  have := p.1
  omega

end Collatz.Credit
