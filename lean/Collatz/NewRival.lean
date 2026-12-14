import Collatz.WinningColumn

/-!
# When does a word first lose?

A first loss at clock $n$ means that the word survives
through $n-1$ but loses at $n$ (`Multiplier.Fresh`).
We would like to estimate how often this happens late.
The comparison is against paths of all lengths up to $n$.
Can we reduce it to a question about equal lengths?

Yes. Let the winner save $d$ steps. Delete $d$ initial
steps from our path. In the remaining $s=n-d$ steps the
two paths meet **for the first time at their last step**.
Otherwise the same winner would already have beaten an
earlier prefix. When $s>0$ this has a particularly simple
test. The last two input parities must be different.
Each branch of the shortcut map is injective.

We use this alignment as in [the study of saved steps,
§6](https://rstation.ai/problems/collatz/papers/187/v1).
Here we compare multipliers, and we allow the competing
start to be larger.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

def Fresh (w : Word) : Prop :=
  ¬Live w ∧ ∃ p b, w=p++[b] ∧ Live p

def Encounter (u v : Word) : Prop :=
  u.length=v.length ∧ (∃ x y z, Line u x z ∧ Line v y z) ∧
    (u=[] ∨ u.getLast?≠v.getLast?)

def Outruns (v w : Word) (y : Nat) : Prop :=
  v.length≤w.length ∧ ones v≤ones w ∧ Live v ∧
    ∃ x z, Line w x y ∧ Line v z y ∧ Wins z v.length x w.length

theorem winner_at {w : Word} (h : ¬Live w) :
    ∃ v, Outruns v w (residue w) := by
  obtain ⟨x,t,l,a,e,b,f⟩ := choose_path (firstSource w) w.length
  obtain ⟨v,rfl,p⟩ := path_word x t
  have z := source_path w
  have g : walk v.length x=residue w := e.trans z.orbit_eq
  unfold walk at g
  rw [p.orbit_eq] at g
  rw [g] at p
  rw [path_count p,path_count z] at a
  refine ⟨v,l,a,(live_iff p).mpr f,firstSource w,x,z,p,?_⟩
  rcases b with ⟨rfl,j⟩|q
  · rw [j] at f
    exact (h f).elim
  exact q

theorem short_wins {p q : Word} {x z y : Nat} {b : Bool}
    (s : Line (p++[b]) x y) (t : Line (q++[b]) z y)
    (w : Wins z (q++[b]).length x (p++[b]).length) :
    Wins z q.length x p.length := by
  have t1 : ∃ y, Line p x y ∧ Line q z y := by
    cases b
    · exact ⟨_,(line_false ..).mp s,(line_false ..).mp t⟩
    exact ⟨_,((line_true ..).mp s).2,((line_true ..).mp t).2⟩
  obtain ⟨_,e,f⟩ := t1
  rw [Wins,path_count s,path_count t,ones_append,ones_append,
    List.length_append,List.length_append,Nat.pow_add,Nat.pow_add,Nat.pow_add,
    Nat.pow_add,Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (3^ones p)] at w
  rw [Wins,path_count e,path_count f]
  exact (scale (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))).mp w

theorem Fresh.earlier {p : Word} {b : Bool} (h : Fresh (p++[b])) :
    Live p := by
  obtain ⟨_,q,i,g,f⟩ := h
  obtain ⟨rfl,_⟩ := List.append_inj g (by simpa using congrArg List.length g)
  exact f

theorem unsnoc {v : Word} (h : v≠[]) : ∃ q j, v=q++[j] := by
  have a := List.reverse_reverse v
  generalize e : v.reverse = w at a
  cases w with
  | nil => simp_all
  | cons b w => exact ⟨w.reverse,b,by simpa using a.symm⟩

theorem last_parity {w v : Word} {y : Nat} (h : Fresh w)
    (b : Outruns v w y) (v0 : v≠[]) : w.getLast?≠v.getLast? := by
  obtain ⟨p,i,rfl,hp⟩ := h.2
  obtain ⟨q,j,rfl⟩ := unsnoc v0
  intro e
  obtain rfl : i=j := by simpa using e
  obtain ⟨l,a,_,x,z,s,t,f⟩ := b
  simp only [List.length_append,ones_append] at l a
  have c : ∃ y, Line p x y ∧ Line q z y := by
    cases i
    · exact ⟨_,(line_false ..).mp s,(line_false ..).mp t⟩
    exact ⟨_,((line_true ..).mp s).2,((line_true ..).mp t).2⟩
  obtain ⟨y,m,n⟩ := c
  apply (live_iff m).mp hp
  refine ⟨z,q.length,by omega,?_,n.orbit_eq.trans m.orbit_eq.symm,short_wins s t f⟩
  rw [path_count n,path_count m]
  omega

theorem align {p u v : Word} {y : Nat} (h : Fresh (p++u))
    (b : Outruns v (p++u) y) (l : u.length=v.length) : Encounter u v := by
  have r := b
  obtain ⟨_,_,_,x,z,s,t,_⟩ := b
  obtain ⟨w,_,a⟩ := s.split
  refine ⟨l,⟨w,z,y,a,t⟩,?_⟩
  by_cases f : u=[]
  · exact Or.inl f
  have v0 : v≠[] := by intro e; simp [e] at l; contradiction
  obtain ⟨q,j,rfl⟩ := unsnoc f
  exact Or.inr (by simpa using last_parity h r v0)

/-!
## Exercise 19.7

**Statement.** For a ballot word $w$ prove
$C(w)\le |w|\,3^{h(w)}$, where
$2^{|w|}y=3^{h(w)}x+C(w)$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Append a fall to a prefix $p$ and the correction stays
unchanged. Append a rise and it becomes $3C(p)+2^{|p|}$.
The ballot condition bounds $2^{|p|}$ by $3^{h(p)}$.
Thus each step increases $C/3^h$ by at most one.
In fact a rise increases it by at most $1/3$.

</details>
-/

theorem Ballot.correction {w : Word} (h : Ballot w) :
    C w≤w.length*3^ones w := by
  revert h
  rw [← List.reverse_reverse w]
  generalize w.reverse = u
  induction u with
  | nil => simp [C]
  | cons i p ih =>
    rw [List.reverse_cons]
    intro h
    have a := h.prefix
    have b := ih a
    cases i
    · simp [C_append,C,ones,Nat.succ_mul] at b ⊢
      exact Nat.le_trans b (Nat.le_add_right ..)
    rw [C_append,ones_append,List.length_append,show ones [true]=1 by decide,
      show C [true]=1 by decide,show [true].length=1 by decide,Nat.pow_one,
      Nat.pow_succ,Nat.succ_mul (p.reverse.length),Nat.mul_one,← Nat.mul_assoc (p.reverse.length)]
    have c := Nat.mul_le_mul_right 3 b
    have d := a.bound
    omega

theorem Outruns.score {w v : Word} {y : Nat} (b : Outruns v w y) :
    3^ones w*2^v.length≤3^ones v*2^w.length := by
  obtain ⟨_,_,_,_,_,s,t,e⟩ := b
  rw [Wins,path_count s,path_count t,Prefer] at e
  omega

theorem Outruns.gap {p u v : Word} {y : Nat} (b : Outruns v (p++u) y)
    (l : u.length=v.length) : ones u≤ones v+p.length ∧ ones v≤ones u+p.length := by
  have f := b.score
  have g := b.2.1
  rw [List.length_append,l,Nat.pow_add,← Nat.mul_assoc] at f
  have c := Nat.le_of_mul_le_mul_right f (Nat.two_pow_pos _)
  have a := Nat.le_trans c (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by decide : 2≤3) _))
  rw [← Nat.pow_add] at a
  have k := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp a
  have z : ones p≤p.length := List.count_le_length
  rw [ones_append] at k g
  omega

theorem first_pair {w : Word} (h : Fresh w) :
    ∃ p u v, w=p++u ∧ Outruns v w (residue w) ∧ Encounter u v ∧
      ones u≤ones v+p.length ∧ ones v≤ones u+p.length := by
  obtain ⟨v,b⟩ := winner_at h.1
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le b.1
  have g : (w.drop d).length=v.length := by rw [List.length_drop];omega
  have f := List.take_append_drop d w
  have a : Outruns v (w.take d++w.drop d) (residue w) := by rwa [f]
  exact ⟨_,_,v,f.symm,b,align (by rwa [f]) a g,a.gap g⟩

end Collatz.Multiplier
