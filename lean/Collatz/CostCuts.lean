import Collatz.PieceCost

/-!
# Exactly four pieces, allowing empty ones

Cut three times, resetting the cost each time. Use
whatever remains as the fourth piece. If there is
anything left for it, each earlier piece cost at
least $Q$, so the last costs at most $Q$. If we
already used up the word, fill the remaining places
with empty words.

This split (`DropScan.SplitCost`) always exists for
a word within the total budget. No word has two valid
splits. The test for an early cut is local to its own
piece once the lengths of all pieces are given.

The first two pieces together always cover **at least
half the steps** (`DropScan.cut_middle`). Indeed, if
there is more word to come, their combined cost is at
least $2Q$. Yet the prefix of length $a$ has already
passed the half test, so eight times its cost is below
$11a+5$. Together these imply $2a\ge t$. This will
bound how much output we might need to keep at once.
-/

namespace Collatz.DropScan

open ResidueProduct

variable {u v w z y : Word} {i h q t n : Nat}

def SplitCost (q : Nat) (u v w z : Word) :=
  Cut q u (v++w++z) ∧ Cut q v (w++z) ∧ Cut q w z ∧ cost z≤q

theorem cost_split (g : 0<q) (p : cost y≤4*q) :
    ∃ u v w z, joinFour u v w z=y ∧ SplitCost q u v w z := by
  obtain ⟨u,r,e,a⟩ : ∃ u r, u++r=y ∧ Cut q u r := ⟨_,_,cut_spec y g⟩
  obtain ⟨v,s,f,b⟩ : ∃ v s, v++s=r ∧ Cut q v s := ⟨_,_,cut_spec r g⟩
  obtain ⟨w,z,j,d⟩ : ∃ w z, w++z=s ∧ Cut q w z := ⟨_,_,cut_spec s g⟩
  subst y r s
  refine ⟨u,v,w,z,by simp [joinFour],by rwa [List.append_assoc],b,d,?_⟩
  by_cases h : z=[]
  · rw [h];exact Nat.zero_le _
  have g1 := a.2.2 (by simp [h])
  have g2 := b.2.2 (by simp [h])
  have g3 := d.2.2 h
  simp only [cost_join] at p
  omega

theorem split_unique {u' v' w' z' : Word}
    (s : SplitCost q u v w z) (r : SplitCost q u' v' w' z')
    (e : joinFour u v w z=joinFour u' v' w' z') :
    u=u' ∧ v=v' ∧ w=w' ∧ z=z' := by
  simp only [SplitCost,List.append_assoc] at s r
  simp only [joinFour,List.append_assoc] at e
  obtain ⟨i,e⟩ := cut_unique s.1 r.1 e
  obtain ⟨j,e⟩ := cut_unique s.2.1 r.2.1 e
  exact ⟨i,j,cut_unique s.2.2.1 r.2.2.1 e⟩

theorem pieces_short (s : SplitCost q u v w z) :
    cost u≤q+1 ∧ cost v≤q+1 ∧ cost w≤q+1 ∧ cost z≤q+1 :=
  ⟨s.1.2.1,s.2.1.2.1,s.2.2.1.2.1,Nat.le.step s.2.2.2⟩

theorem cut_middle (e : joinFour u v w z=y) (p : passes halfLine 0 0 y)
    (s : SplitCost (quota y.length) u v w z) :
    y.length≤2*(u++v).length := by
  have r := (pass_pair halfLine 0 0 (u++v) (w++z)).mp (by rw [← e] at p;exact p)
  have j := cost_line _ r.1
  by_cases l : w++z=[]
  · rw [← e,joinFour,l,List.append_nil];omega
  have a := s.1.2.2 (by rw [List.append_assoc];simp [l])
  have b := s.2.1.2.2 l
  rw [cost_join] at j
  unfold quota at a b
  omega

end Collatz.DropScan
