import Collatz.FirstLoss
import Collatz.OneFall

/-!
# Chapter overview

So far we have often fixed the starting interval and the time,
then counted the heights. Reverse the question. Pick a destination
$y$ and a positive number $h$ of rises (`oddCount`). Which times
$t$ allow us to reach $y$ from **some odd start** $x$? In symbols
we want $T^t(x)=y$ (`walk`) with exactly $h$ odd inputs.
The starting number may now be as large as needed.

For example take $y=17$ and $h=2$. The first possible time
is 2, witnessed by $7\to11\to17$. Time 3 is impossible.
Time 4 works. Time 5 fails. **Every time from 6 onwards works.**
We will see why these two missing times are the only kind of
gap for $h\ge2$ and why the answer changes when we also require
the start to be prime to three.
-/

/-!
# A deadline or an exact time?

We distinguish three requirements.

* `InverseTime.AnyStart` allows any initial parity.
* `InverseTime.OddStart` requires the first input to be odd.
* `InverseTime.UnitStart` also excludes multiples of three.

In each case the parameters are the rise count $h$,
destination $y$ and exact time $t$, in that order.
For an odd start the first step uses a rise, so $y$ is
prime to three whenever $t>0$.

Why keep the first version? Allowing an even start converts
a deadline into an exact time. If $x$ arrives in $s\le t$
steps, then $2^{t-s}x$ uses the extra time to halve its way
to $x$, with no additional rises. Conversely, drop all the
initial falls. If $h>0$ an odd start remains.
-/

namespace Collatz.InverseTime

open ResidueProduct WordGrowth Neighbors Fibers

def AnyStart (h y t : Nat) := ∃ x, walk t x=y ∧ oddCount t x=h

def OddStart (h y t : Nat) := ∃ x, x%2=1 ∧ walk t x=y ∧ oddCount t x=h

def UnitStart (h y t : Nat) := ∃ x, x%2=1 ∧ x%3≠0 ∧ walk t x=y ∧ oddCount t x=h

def First (h y m : Nat) := OddStart h y m ∧ ∀ t, OddStart h y t → m≤t

theorem OddStart.any {h y t : Nat} (p : OddStart h y t) : AnyStart h y t := by
  obtain ⟨x,_,q⟩ := p
  exact ⟨x,q⟩

theorem UnitStart.odd {h y t : Nat} (p : UnitStart h y t) : OddStart h y t := by
  obtain ⟨x,o,_,q⟩ := p
  exact ⟨x,o,q⟩

theorem AnyStart.bound {h y t : Nat} (p : AnyStart h y t) : h≤t := by
  obtain ⟨x,_,rfl⟩ := p
  have := split_count t x
  omega

theorem AnyStart.later {h y s t : Nat} (p : AnyStart h y s) (l : s≤t) : AnyStart h y t := by
  induction l with
  | refl => exact p
  | step l ih =>
    obtain ⟨x,q,a⟩ := ih
    have e : T (2*x)=x := by unfold T;split <;> omega
    exact ⟨2*x,by rw [walk,orbit,e]; exact q,by rw [oddCount,e,a];simp⟩

theorem by_deadline {h y t : Nat} (p : 0<h) :
    AnyStart h y t ↔ ∃ s, s≤t ∧ OddStart h y s := by
  refine ⟨?_,fun ⟨s,l,r⟩ => r.any.later l⟩
  induction t with
  | zero => intro q; have := q.bound; omega
  | succ t ih =>
    rintro ⟨x,e,n⟩
    by_cases c : x%2=1
    · exact ⟨_,Nat.le_refl _,x,c,e,n⟩
    rw [oddCount,show x%2=0 by omega,Nat.zero_add] at n
    obtain ⟨s,l,r⟩ := ih ⟨T x,e,n⟩
    exact ⟨s,by omega,r⟩

theorem First.deadline {h y m : Nat} (p : First h y m) (z : 0<h) (t : Nat) :
    AnyStart h y t ↔ m≤t := by
  constructor
  · intro q
    obtain ⟨s,l,r⟩ := (by_deadline z).mp q
    exact Nat.le_trans (p.2 _ r) l
  exact p.1.any.later

theorem OddStart.prime {h y t : Nat} (p : OddStart h y t) (z : 0<h) : y%3≠0 := by
  have := p.any.bound
  obtain ⟨x,o,rfl,_⟩ := p
  cases t with
  | zero => omega
  | succ n => exact after_odd o n

/-!
## When the deadline cannot be met exactly

Write $d=t-h$. For a word $w$ the affine congruence
(`ResidueProduct.Root`) specifies $y$ modulo $3^h$.
In the preceding chapter the block number was important.
Here we just choose the block containing the witness for
our prescribed $y$.

The relevant residue for a digit list $u$ is
`Fibers.finish` in block zero. A path exists at the
specified time and rise count precisely when such a list
gives $y\bmod3^h$. An odd path is equivalent to a list
with a zero digit. We can therefore use the complete
[zero digit criterion](results.html#r-zero-digit).
-/

theorem path_digits {x h y d : Nat} (z : 0<h) (e : walk (h+d) x=y)
    (n : oddCount (h+d) x=h) :
    ∃ u, legal d u ∧ u.length=h ∧ y%3^h=finish 0 d u ∧ (x%2=1 ↔ 0 ∈ u) := by
  obtain ⟨w,m,p⟩ := path_word x (h+d)
  rw [show orbit T (h+d) x=y from e] at p
  have a : ones w=h := by rw [← path_count p,m,n]
  have b : w.count false=d := by have := totals w;omega
  obtain ⟨l,r⟩ := normal w
  rw [b] at l r
  refine ⟨levels w,l,(levels_length w).trans a,?_,first_odd p (by omega)⟩
  rw [finish,r,endpoint,Nat.mul_zero,Nat.add_zero,← a]
  exact (root_iff w y).mp p.root

theorem realize {u : List Nat} {h y d : Nat} (z : 0<h) (l : legal d u)
    (a : u.length=h) (p : y%3^h=finish 0 d u) :
    ∃ x, walk (h+d) x=y ∧ oddCount (h+d) x=h ∧ (x%2=1 ↔ 0 ∈ u) := by
  obtain ⟨n,f,b⟩ := assembled l
  let w := assemble d u
  have m : w.length=h+d := by
    have v := totals (assemble d u)
    unfold w
    omega
  have k : Root w y := by
    rw [root_iff,show ones w=h from n.trans a,p,finish,endpoint,Nat.mul_zero,Nat.add_zero]
  obtain ⟨x,q⟩ := k.line
  refine ⟨x,?_,?_,?_⟩
  · rw [← m]
    exact q.orbit_eq
  · rw [← m,path_count q]
    exact n.trans a
  · rw [first_odd q (by omega),show levels w=u from b]

theorem special_zero {d h : Nat} (p : exceptional d h) :
    finish 0 d (List.replicate h (special d))=missingResidue d h := by
  rw [special_finish 0 (h+d) rfl p,missingValue,Nat.add_sub_cancel,Nat.mul_zero,Nat.add_zero]

theorem at_length {h d y : Nat} (z : 0<h) :
    OddStart h y (h+d) ↔
      AnyStart h y (h+d) ∧ ¬(exceptional d h ∧ y%3^h=missingResidue d h) := by
  constructor
  · intro p
    refine ⟨p.any,?_⟩
    obtain ⟨x,o,e,n⟩ := p
    obtain ⟨u,l,a,k,b⟩ := path_digits z e n
    rintro ⟨q,r⟩
    have ll := repeat_legal (special_le q.1) h
    have f : finish 0 d (List.replicate h (special d))=finish 0 d u := by
      rw [special_zero q,← r,k]
    exact special_hidden q ⟨u,l,b.mp o,(equal_finish 0 ll l (by simp [a])).mp f⟩
  · rintro ⟨⟨x,e,n⟩,f⟩
    obtain ⟨u,l,a,k,_⟩ := path_digits z e n
    have c : OddCopy d u := by
      apply Classical.byContradiction
      intro q
      obtain ⟨p,s⟩ := hidden_list l (by omega) q
      have r := (equal_finish 0 l (repeat_legal (special_le p.1) _) s.1).mpr s
      rw [special_zero p,a] at r
      rw [a] at p
      exact f ⟨p,k.trans r⟩
    obtain ⟨v,m,o,s⟩ := c
    rw [(equal_finish 0 l m s.1).mpr s] at k
    obtain ⟨w,p,r,b⟩ := realize z m (s.1.symm.trans a) k
    exact ⟨w,b.mpr o,p,r⟩

/-!
## Exercise 18.1

**Statement.** How can a deadline of three steps work
for $y=17$, $h=2$ when there is no exact odd start
at time three?

<details class="proof" markdown="1">
<summary>Solution</summary>

We have $14\to7\to11\to17$. A fall uses the available
extra step. The target $17$ is $8\bmod9$, which is the
missing residue at one fall. At time four the odd path
$29\to44\to22\to11\to17$ works.

</details>
-/

end Collatz.InverseTime
