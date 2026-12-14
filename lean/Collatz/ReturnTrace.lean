import Collatz.RunLimit

/-!
# A list which remembers the order of the cuts

The bound on a single return gives us a point before its first
loop step. The bound on a later climb uses the number of visits
since a specified point. To use both at once, keep **one pair per
return**, in order. The pair (`Entry`) stores the value at the cut
and the number of loop steps in this return.

The relation `Trace x rows y` says the rows really can be read
in order on a path from $x$ to $y$. Each cut is reached with no
new visit. Leaving the cut and finishing its return gives exactly
one visit. Thus consecutive cuts lie one visit apart, even if
neither cut itself is in $20\bmod27$.

The order matters. If some cuts have small values, they can each
start a fresh bound on the later climbs. We will be able to start
reading a closed list at **any** one of these cuts.
-/

namespace Collatz.Ledger

open Windows VisitPieces

/-- Reach $y$ from $x$ after exactly $j$ new visits, in any number of steps. -/
def Reach (x j y : Nat) : Prop := ∃ t, walk t x=y ∧ arrivals t x=j

theorem Reach.zero (x : Nat) : Reach x 0 x := ⟨0,rfl,rfl⟩

theorem Reach.add {x y z i j : Nat} (a : Reach x i y) (b : Reach y j z) :
    Reach x (i+j) z := by
  obtain ⟨s,rfl,rfl⟩ := a
  obtain ⟨t,rfl,rfl⟩ := b
  exact ⟨s+t,orbit_add T _ _ _,arrivals_add _ _ _⟩

structure Entry where
  value : Nat
  loops : Nat

/-- The recorded number of loop steps can all be seen before
the next visit, starting from the recorded value. -/
def Entry.valid (e : Entry) : Prop :=
  ∃ u, arrivals u e.value=0 ∧ selfSteps u e.value=e.loops

inductive Trace : Nat → List Entry → Nat → Prop
  | nil (x : Nat) : Trace x [] x
  | cons {x y z : Nat} {a : Entry} {l : List Entry}
      (before : Reach x 0 a.value) (afterCut : Reach a.value 1 y)
      (tail : Trace y l z) : Trace x (a::l) z

theorem Trace.reach {x y : Nat} {l : List Entry} (t : Trace x l y) :
    Reach x l.length y := by
  induction t with
  | nil => exact Reach.zero _
  | @cons x y z a l p q _ ih =>
    simpa only [Nat.zero_add,List.length_cons,Nat.add_comm 1] using (p.add q).add ih

theorem Trace.append {x y z : Nat} {l m : List Entry}
    (t : Trace x l y) (u : Trace y m z) : Trace x (l++m) z := by
  induction t with
  | nil => exact u
  | cons p q _ ih => exact .cons p q (ih u)

theorem Trace.split {x z : Nat} {l m : List Entry} (t : Trace x (l++m) z) :
    ∃ y, Trace x l y ∧ Trace y m z := by
  induction l generalizing x with
  | nil => exact ⟨x,.nil x,t⟩
  | cons a l ih =>
    cases t with
    | cons p q tail =>
      obtain ⟨y,left,right⟩ := ih tail
      exact ⟨y,.cons p q left,right⟩

/-- Choose the first row of a closed list without changing its multiset. -/
theorem Trace.rotate {x : Nat} {l : List Entry} (t : Trace x l x)
    {a : Entry} (mem : a∈l) :
    ∃ y r, Trace y (a::r) y ∧ (a::r).Perm l := by
  obtain ⟨p,s,rfl⟩ := List.append_of_mem mem
  obtain ⟨y,left,right⟩ := t.split
  exact ⟨y,s++p,right.append left,by change ((a::s)++p).Perm _; exact List.perm_append_comm⟩

/-!
## Recording a first return

The cut precedes any loop step. We can remove the last step,
which enters the section and hence cannot itself be a loop step.
The part from the cut up to that last step is just the stretch
needed by `Windows.run_limit`. The next lemma checks both endpoints
of this bookkeeping, including a cut at the very first or very
last input.
-/

theorem record {x t i : Nat} (lt : i<t) (hit : InS (walk t x))
    (none : arrivals (t-1) x=0) (early : selfSteps i x=0) :
    let a := Entry.mk (walk i x) (selfSteps t x)
    Reach x 0 a.value ∧ Reach a.value 1 (walk t x) ∧ a.valid := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  rw [Nat.succ_sub_one] at none
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show i≤n by omega)
  have once := Anchor.one_visit (by omega) hit none
  have endAt : arriving (walk (i+u) x)=1 := by
    rw [Anchor.count_one,none] at once; omega
  have v := self_on_visit endAt
  rw [Anchor.self_add i u x,early,Nat.zero_add] at v
  rw [arrivals_add] at none
  change arrivals (i+u+1) x=1 at once
  rw [Nat.add_assoc,arrivals_add] at once
  change Reach x 0 (walk i x) ∧ Reach (walk i x) 1 (walk (i+u+1) x) ∧ _
  exact ⟨⟨i,rfl,by omega⟩,⟨u+1,by rw [Nat.add_assoc]; exact (orbit_add T _ _ _).symm,
    by omega⟩,⟨u,by dsimp; omega,v.symm⟩⟩

/-- A bound at an earlier value pays for a row reached $j$ visits later. -/
theorem Entry.later {x j B : Nat} {e : Entry} (ok : e.valid)
    (high : Large x) (bound : Bound x B) (d : Reach x j e.value) :
    (1000*e.loops+2000)*200^j≤(B+2000)*317^j := by
  obtain ⟨u,none,count⟩ := ok
  obtain ⟨t,stop,rfl⟩ := d
  rw [← count,← stop]
  rw [← stop] at none
  exact run_limit high bound none

/-!
## Using a restart between two cuts

If the new bound was obtained after fewer than $j$ visits,
the path to the later cut must pass through the restart.
No bound on the number of steps to that point is needed. The
strict inequality on visits is important since two points
with the same visit count could be in either order.
-/

theorem Reach.after {x j y t : Nat} (path : Reach x j y) (lt : arrivals t x<j) :
    ∃ n, arrivals t x+n=j ∧ Reach (walk t x) n y := by
  obtain ⟨s,rfl,rfl⟩ := path
  have le : t≤s := by
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s≤t)
    rw [arrivals_add] at lt
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨_,(arrivals_add _ _ _).symm,k,(orbit_add T _ _ _).symm,rfl⟩

theorem Entry.restarted {x j t B I d A : Nat} {e : Entry} (ok : e.valid)
    (high : Large x) (path : Reach x j e.value)
    (lt : arrivals t x<j) (idx : d+arrivals t x=I)
    (b : Bound (walk t x) B) (price : (B+2000)*200^I<A*317^I) :
    (1000*e.loops+2000)*200^(d+j)<A*317^(d+j) := by
  obtain ⟨n,eq,tail⟩ := path.after lt
  have h := Entry.later ok (high.after t) b tail
  rw [← eq,← Nat.add_assoc,idx,Nat.pow_add,Nat.pow_add,
    Nat.mul_left_comm,Nat.mul_left_comm A]
  have g := Nat.mul_le_mul_left (200^I) h
  rw [← Nat.mul_assoc (200^I) (B+2000),Nat.mul_comm (200^I) (B+2000)] at g
  refine Nat.lt_of_le_of_lt g ?_
  rw [← Nat.mul_assoc (317^I) A,Nat.mul_comm (317^I) A]
  exact Nat.mul_lt_mul_of_pos_right price (Nat.pow_pos (by decide))

end Collatz.Ledger
