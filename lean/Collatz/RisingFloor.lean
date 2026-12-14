import Collatz.CopyGap
import Collatz.PairOffset

/-!
# How often does the earlier rival improve?

For a winning word of length $n$, let $B$ be the earlier
profile in units of $2^{-n}$ at its least endpoint
(`Multiplier.earlier`). Divide by $H=3^h$ for its $h$
rises. If $B/H$ is small a large fraction of copies give
first appearances. If it is near one only the very last
copies can qualify.

There are two simple constraints. First, **$B/H$ can only
increase** as we extend a winning word. Any earlier path
can take the same next step after it meets ours. Second,
**$B/H\ge 2/3$** for every nonempty winner. Drop just the
first step. Take the remaining path as the earlier rival.
This lower bound will allow us to count improvements by
the same methods as losses in [Chapter 19](Chapter19.html).
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {w v p u : Word} {x y z : Nat} {i : Bool}

def earlier (w : Word) := previous w.length (residue w)

theorem earlier_eq (h : Live w) (a : Line w x y) :
    previous w.length y = earlier w := by
  have k : walk w.length x=y := a.orbit_eq
  rw [← k,← Nat.mod_add_div x (2^w.length),← a.source,previous_period h]
  unfold earlier walk
  rw [(source_path w).orbit_eq]

theorem earlier_lt (h : Live w) : earlier w < 3^ones w := by
  have g := previous_lt h
  rw [path_count (source_path w),walk,(source_path w).orbit_eq] at g
  exact g

theorem earlier_bound (h : Live w) (a : Line w x y) (b : Line v z y)
    (l : v.length<w.length) : 2^w.length*3^ones v ≤ 2^v.length*earlier w := by
  have g := before_bound l (show walk v.length z=y from b.orbit_eq)
  rwa [path_count b,earlier_eq h a] at g

theorem earlier_attained (h : Live w) (a : Line w x y) (l : 0<w.length) :
    ∃ v z, Line v z y ∧ Live v ∧ v.length<w.length ∧
      2^w.length*3^ones v = 2^v.length*earlier w := by
  obtain ⟨t,j,d,e,r⟩ := before_witness (y:=y) l
  obtain ⟨z,s,k,_,f,g,b⟩ := choose_score t j
  obtain ⟨v,rfl,m⟩ := path_word z s
  have q : orbit T v.length z=y := f.trans e
  rw [q] at m
  have t1 := Nat.lt_of_le_of_lt k d
  refine ⟨v,z,m,(live_iff m).mpr b,t1,Nat.le_antisymm (earlier_bound h a m t1) ?_⟩
  rw [earlier_eq h a] at r
  rw [path_count m] at g
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos j)
  calc
    _ = 2^v.length * (2^j*earlier w) := by ac_rfl
    _ = 2^w.length * (3^oddCount j t * 2^v.length) := by rw [← r];ac_rfl
    _ ≤ 2^w.length * (3^ones v * 2^j) := Nat.mul_le_mul_left _ g
    _ = _ := by ac_rfl

theorem earlier_append (a : Live (w++u)) :
    earlier w * 3^ones u ≤ earlier (w++u) := by
  by_cases e : w=[]
  · simp [e,earlier,previous]
  have t := source_path (w++u)
  obtain ⟨y,b,c⟩ := t.split
  obtain ⟨v,z,f,_,l,m⟩ := earlier_attained a.prefix b (List.length_pos_iff.mpr e)
  have q := earlier_bound a t (f.append c) (by simpa using l)
  rw [List.length_append,List.length_append,ones_append,Nat.pow_add,Nat.pow_add,Nat.pow_add] at q
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (v.length+u.length))
  rw [Nat.pow_add]
  refine Nat.le_trans (Nat.le_of_eq ?_) q
  calc
    _ = 2^u.length*(2^v.length*earlier w)*3^ones u := by ac_rfl
    _ = _ := by rw [← m];ac_rfl

theorem earlier_floor (a : Live w) (h : w≠[]) :
    2*3^ones w ≤ 3*earlier w := by
  rcases w with _|⟨i,w⟩
  · contradiction
  have k : [i]++w=i::w := rfl
  rw [← k] at a ⊢
  have f := a.prefix.bound
  have e : i=true := by cases i; exact absurd f (by decide);rfl
  subst i
  have b := earlier_append a
  rw [show earlier [true]=2 by decide] at b
  rw [ones_append,Nat.pow_add,show 3^ones [true]=3 by decide]
  omega

def Improved (w : Word) := Live w ∧
  ∃ p i, w=p++[i] ∧ earlier p*3^ones [i]<earlier w

theorem Improved.positive (a : Improved w) : 0<w.length := by
  obtain ⟨_,p,i,rfl,_⟩ := a
  simp

theorem Improved.last (a : Improved (p++[i])) :
    earlier p*3^ones [i]<earlier (p++[i]) := by
  obtain ⟨_,q,j,e,f⟩ := a
  obtain ⟨rfl,t⟩ := List.append_inj e (by simpa using congrArg List.length e)
  rw [← t] at f
  exact f

/-!
## A new best rival must meet us at the last step

Take an earlier arrival attaining the bound. We can
choose a winning representative of that arrival. If
our relative bound has just increased (`Multiplier.Improved`),
the last two parities must differ, unless the earlier
path was empty. Otherwise cancelling their common last
step already gives as good a ratio one step earlier.
-/

def Pursues (v w : Word) :=
  Live w ∧ Live v ∧ v.length<w.length ∧ Root v (residue w) ∧
    2^w.length * 3^ones v = 2^v.length * earlier w

theorem Improved.attained (a : Improved w) : ∃ v, Pursues v w := by
  obtain ⟨v,z,t,h,l,g⟩ := earlier_attained a.1 (source_path w) a.positive
  exact ⟨v,a.1,h,l,t.root,g⟩

theorem Pursues.fewer (a : Pursues v w) : ones v < ones w := by
  obtain ⟨z,b⟩ := a.2.2.2.1.line
  have t := source_path w
  have e : walk v.length z=walk w.length (firstSource w) := b.orbit_eq.trans t.orbit_eq.symm
  have r := later_rises a.2.2.1 a.1 e
  rwa [path_count b,path_count t] at r

theorem Pursues.close (a : Pursues v w) :
    2^v.length*3^ones w < 2*(2^w.length*3^ones v) := by
  have e := earlier_floor a.1 (by intro e;have := a.2.2.1;simp [e] at this)
  have j : 0<3^ones w := Nat.pow_pos (by decide)
  rw [a.2.2.2.2,← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem Pursues.last (a : Pursues v w) (g : Improved w) (e : v≠[]) :
    w.getLast?≠v.getLast? := by
  obtain ⟨q,j,rfl⟩ := unsnoc e
  obtain ⟨p,i,rfl,t⟩ := g.2
  intro b
  obtain rfl : i=j := by simpa using b
  obtain ⟨x,h⟩ := a.2.2.2.1.line
  have s := source_path (p++[i])
  have eq : ∃ y, Line p (firstSource (p++[i])) y ∧ Line q x y := by
    cases i
    · exact ⟨_,(line_false ..).mp s,(line_false ..).mp h⟩
    exact ⟨_,((line_true ..).mp s).2,((line_true ..).mp h).2⟩
  obtain ⟨y,m,n⟩ := eq
  have f := earlier_bound a.1.prefix m n (by simpa using a.2.2.1)
  have r := a.2.2.2.2
  rw [List.length_append,List.length_append,ones_append,Nat.pow_add,Nat.pow_add,Nat.pow_add] at r
  apply Nat.not_le_of_lt t
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.two_pow_pos q.length)
    (Nat.two_pow_pos [i].length))
  rw [← r]
  calc
    _ = (2^p.length*3^ones q)*(2^[i].length*3^ones [i]) := by ac_rfl
    _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_right _ f) (Nat.le_of_eq (by ac_rfl))

theorem Pursues.meet (a : Pursues v (p++u)) (g : Improved (p++u)) (l : u.length=v.length) :
    Encounter u v := by
  obtain ⟨x,b⟩ := a.2.2.2.1.line
  obtain ⟨y,_,f⟩ := (source_path (p++u)).split
  refine ⟨l,⟨y,x,_,f,b⟩,?_⟩
  by_cases e : u=[]
  · exact Or.inl e
  have v0 : v≠[] := by intro e; simp [e] at l; contradiction
  obtain ⟨q,j,rfl⟩ := unsnoc e
  exact Or.inr (by simpa using a.last g v0)

/-!
## Exercise 21.2

**Statement.** Follow the first 19 steps from $239$.
A rise multiplies $H$ by three and a fall leaves it
unchanged. At which steps does $B/H$ increase?

<details class="proof" markdown="1">
<summary>Solution</summary>

The increases occur at steps $1,12,19$. The successive
ratios are $2/3$, $64/81$ and $524288/531441$. For example
step 12 ends at $1154$ with $H=19683$. The best earlier
arrival has $B=15552$. The ratio is already larger than
that obtained by dropping the first step. At step 19,
simply starting at $244$ gives the new best earlier arrival.

</details>
-/

def ratioTest (x n b h : Nat) :=
  decide (previous n (walk n x)*h=b*3^oddCount n x)

theorem changes_example :
    (List.range 19).all (fun j =>
      if j<11 then ratioTest 239 (j+1) 2 3
      else if j<18 then ratioTest 239 (j+1) 64 81
      else ratioTest 239 (j+1) 524288 531441) = true := by decide +kernel

end Collatz.Multiplier
