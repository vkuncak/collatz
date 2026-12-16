import Collatz.StreamTritLookup

/-!
# The previous occupied node

Two visits at the same height form an edge if they are
consecutive in rise count among **winning** visits.
Every nonempty winning path has a unique predecessor.
Indeed, there is always a mark at depth zero (the empty
path). Stop at the greatest occupied depth strictly below
the new one. Its label pins down the earlier date and
start, even when the target is large.
-/

namespace Collatz.Credit

open Multiplier

def Edge (d x s v : Nat) :=
  Visit (walk s v) (oddCount d x) d x ∧ ¬Loss v s ∧ oddCount d x<oddCount s v ∧
    ∀ b, oddCount d x<b → b<oddCount s v → ¬Marked (walk s v) b

variable {x d y s v a b i r t u : Nat}

theorem at_root (y : Nat) : Visit y 0 0 y := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨v,s,l,_,e,g⟩
  have : s=0 := by omega
  subst s
  change v=y at e
  subst v
  unfold Wins Prefer at g
  omega

theorem last_mark (y n : Nat) :
    ∃ a, a≤n ∧ Marked y a ∧ ∀ b, a<b → b≤n → ¬Marked y b := by
  induction n with
  | zero =>
    exact ⟨0,Nat.le_refl _,⟨0,y,at_root y⟩,fun _ b h => by omega⟩
  | succ n ih =>
    by_cases l : Marked y (n+1)
    · exact ⟨_,Nat.le_refl _,l,fun _ t q => by omega⟩
    obtain ⟨a,h,g,f⟩ := ih
    refine ⟨a,by omega,g,?_⟩
    intro b j k
    rcases Nat.eq_or_lt_of_le k with rfl|m
    · exact l
    exact f _ j (by omega)

theorem previous (p : ¬Loss v s) (l : 0<s) : ∃ d x, Edge d x s v := by
  have g : 0<oddCount s v := later_rises l p (show walk 0 (walk s v)=walk s v by rfl)
  obtain ⟨a,k,⟨d,x,q⟩,f⟩ := last_mark (walk s v) (oddCount s v-1)
  refine ⟨d,x,⟨q.1,rfl,q.2.2⟩,p,?_,?_⟩
  · rw [q.2.1];omega
  intro b z u
  rw [q.2.1] at z
  exact f b z (by omega)

theorem Edge.mark (h : Edge d x s v) : Marked (walk s v) (oddCount d x) :=
  ⟨d,x,h.1⟩

theorem Edge.unique (p : Edge d x s v) (q : Edge t u s v) : d=t ∧ x=u := by
  have a := p.2.2.1
  have b := q.2.2.1
  rcases Nat.lt_trichotomy (oddCount d x) (oddCount t u) with l|l|l
  · exact False.elim (p.2.2.2 _ l b q.mark)
  · exact Visit.equal p.1 (by rw [l];exact q.1)
  exact False.elim (q.2.2.2 _ l a p.mark)

theorem Edge.later (p : Edge d x s v) : d<s :=
  (p.1.order (show Visit (walk s v) (oddCount s v) s v from ⟨rfl,rfl,p.2.1⟩)).mp p.2.2.1

theorem Edge.loss (p : Edge d x s v) (a : oddCount s v=oddCount d x+(r+1)) :
    NewTrit d r x := by
  rw [NewTrit,p.1.loses,p.1.loses]
  refine ⟨?_,_,p.2.2.1,Nat.le_of_eq a,s,v,rfl,rfl,p.2.1⟩
  rintro ⟨b,l,g,m⟩
  exact p.2.2.2 b l (by omega) m

theorem edge_of_change (p : NewTrit d r x) (g : Visit (walk d x) (oddCount d x+(r+1)) s v) :
    Edge d x s v := by
  have h : Visit (walk d x) (oddCount d x) d x := ⟨rfl,rfl,ordinary p.1⟩
  refine ⟨⟨g.1.symm,rfl,h.2.2⟩,g.2.2,by rw [g.2.1];omega,?_⟩
  intro b f k m
  rw [g.2.1] at k
  exact p.1 ((h.loses r).mpr ⟨b,f,by omega,g.1 ▸ m⟩)

end Collatz.Credit
