import Collatz.StreamGrammar

/-!
# A uniform increment for the grammar

There are only finitely many nonterminals. For each one that
can always add a positive number of zeros to a derivation of
zeros, choose **one** such increment. Their product works
simultaneously for all of them.

Why would a nonterminal have such an increment? Suppose a
derivation from $A$ contains another occurrence of $A$ strictly
below the root. Replace that inner derivation by any derivation
of zeros from $A$. The surrounding part adds a fixed positive
number of zeros. We will use this argument in terms of lengths.
Write `Grammar.around` when a production from one symbol can
surround any length of another with a given number of extra zeros.
-/

namespace Collatz.Separation.Grammar

variable {Q : Type} (g : Grammar Q)

def around (a b : Q) (d : Nat) := ∀ i, g.yields b i → g.yields a (i+d)

def Common (D : Nat) :=
  ∀ a, (∃ d, 0<d ∧ g.around a a d) → g.around a a D

theorem times {a : Q} {d : Nat} (h : g.around a a d) (n : Nat) :
    g.around a a (d*n) := by
  intro i p
  induction n with
  | zero => simpa using p
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc]; exact h _ ih

theorem common : ∃ D, 0<D ∧ g.Common D := by
  have aux (s : List Q) : ∃ D, 0<D ∧
      ∀ a∈s, (∃ d, 0<d ∧ g.around a a d) → g.around a a D := by
    induction s with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons a s ih =>
      obtain ⟨D,p,f⟩ := ih
      by_cases yes : ∃ d, 0<d ∧ g.around a a d
      · obtain ⟨d,q,z⟩ := yes
        refine ⟨D*d,Nat.mul_pos p q,?_⟩
        intro b m h
        rcases List.mem_cons.mp m with rfl|mem
        · rw [Nat.mul_comm]
          exact g.times z D
        · exact g.times (f b mem h) d
      · refine ⟨D,p,?_⟩
        intro b m h
        rcases List.mem_cons.mp m with rfl|mem
        · exact False.elim (yes h)
        · exact f b mem h
  obtain ⟨D,p,f⟩ := aux g.alphabet
  exact ⟨D,p,fun a => f a (g.finite a)⟩

/-!
# Finding one long component

When a stack of $s$ symbols emits more than $sH$ zeros, some
symbol emits more than $H$. Record how many zeros the rest
of the stack contributes. They may precede or follow the
chosen symbol. Since they are all zero we need only their
combined length.
-/

theorem long_piece {s : List Q} {m H : Nat} (z : g.zeros s m)
    (big : s.length*H<m) :
    ∃ b i d, H<i ∧ g.yields b i ∧ m=i+d ∧
      ∀ j, g.yields b j → g.zeros s (j+d) := by
  induction s generalizing m with
  | nil => rw [g.empty] at z; omega
  | cons a s ih =>
    obtain ⟨u,v,p,q,e⟩ := (g.cons a s m).mp z
    rw [List.length_cons,Nat.succ_mul] at big
    by_cases l : H<u
    · exact ⟨a,u,v,l,p,e,fun j w => (g.cons _ _ _).mpr ⟨j,v,w,q,rfl⟩⟩
    obtain ⟨b,i,d,lt,y,x,h⟩ := ih q (by omega)
    exact ⟨b,i,u+d,lt,y,by omega,fun j w =>
      (g.cons _ _ _).mpr ⟨u,j+d,p,h _ w,by omega⟩⟩

theorem child {a : Q} {n H : Nat} (z : g.yields a n) (big : g.bound*H+1<n) :
    ∃ b i d, H<i ∧ g.yields b i ∧ n=i+d ∧ 0<d ∧ g.around a b d := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨s,r,h⟩ := (g.step a [] n).mp z
    rw [List.append_nil] at h
    obtain ⟨b,i,d,l,p,e,f⟩ := g.long_piece (H:=H) h
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right H (g.short _ _ _ r)) (by omega))
    refine ⟨b,i,d+1,l,p,by omega,by omega,?_⟩
    intro j y
    rw [← Nat.add_assoc]
    exact (g.step _ [] _).mpr ⟨s,r,by rw [List.append_nil]; exact f _ y⟩

end Collatz.Separation.Grammar
