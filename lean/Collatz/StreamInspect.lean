import Collatz.StreamSix

/-!
# A common search for two kinds of query

We now have enough theorems to design a very small
program. The instruction `Credit.inspect` takes a Boolean
test $p(s,v)$ of the arrival date and source. Starting
at a target $y$, visit the node itself, then the tree
of the even parent, then that of the odd parent if it
exists. Stop at the first success. With $k$ edges
already taken and $n$ left, the available pairs are
$$
       (k+i,v),\quad i\le n,\quad T^i(v)=y.
$$
A test on $v$ alone queries inverse reachability.
A test on the pair can also compare $v$ with a start
from a different path and compare the two arrival
dates. We pay for the tree only once when the resulting
certificate applies to a whole progression.

The recursion works on a bounded tree and searches
depth first. Its size can be exponential in the deadline.
The advantage we prove is in **reusing the answer**.
-/

namespace Collatz.Credit

open FirstRows

abbrev Query := Nat → Nat → Bool

abbrev Answer := Option (Nat × Nat)

def inspect (p : Query) : Nat → Nat → Nat → Answer
  | 0,k,y => if p k y then some (k,y) else none
  | n+1,k,y =>
    if p k y then some (k,y)
    else inspect p n (k+1) (2*y) <|>
      (if y%3=2 then inspect p n (k+1) (prior y) else none)

variable {p : Query} {n k y s v : Nat}

theorem found (a : inspect p n k y=some (s,v)) :
    p s v=true ∧ ∃ i, i≤n ∧ s=k+i ∧ walk i v=y := by
  induction n generalizing k y with
  | zero =>
    simp only [inspect] at a
    split at a <;> simp at a
    obtain ⟨rfl,rfl⟩ := a
    exact ⟨by assumption,0,Nat.le_refl _,rfl,rfl⟩
  | succ n ih =>
    rw [inspect] at a
    split at a
    · simp at a
      obtain ⟨rfl,rfl⟩ := a
      exact ⟨by assumption,0,Nat.zero_le _,rfl,rfl⟩
    have step (z : Nat) (h : T z=y) (e : inspect p n (k+1) z=some (s,v)) :
        p s v=true ∧ ∃ i, i≤n+1 ∧ s=k+i ∧ walk i v=y := by
      obtain ⟨t,i,b,u,f⟩ := ih e
      refine ⟨t,i+1,by omega,by omega,?_⟩
      exact (orbit_succ T i v).trans ((congrArg T f).trans h)
    cases e : inspect p n (k+1) (2*y) with
    | some a' =>
      rw [e] at a
      exact step (2*y) ((preimages ..).mpr (.inl rfl)) (e.trans a)
    | none =>
      rw [e] at a
      change (if y%3=2 then inspect p n (k+1) (prior y) else none)=_ at a
      split at a
      · exact step _ ((preimages ..).mpr (.inr ⟨by assumption,rfl⟩)) a
      contradiction

theorem missed (a : inspect p n k y=none) (b : s≤n) (e : walk s v=y) :
    p (k+s) v=false := by
  induction n generalizing k y s with
  | zero =>
    have h : s=0 := by omega
    subst s
    change v=y at e
    simpa [inspect,e] using a
  | succ n ih =>
    rw [inspect] at a
    split at a
    · contradiction
    cases s with
    | zero =>
      change v=y at e
      subst v
      simpa using ‹¬p k y=true›
    | succ s =>
      have e := (preimages _ _).mp ((orbit_succ T s v).symm.trans e)
      rw [show k+s.succ=k+1+s by omega]
      cases q : inspect p n (k+1) (2*y) with
      | some a' => rw [q] at a;contradiction
      | none =>
        rcases e with f|⟨m,f⟩
        · exact ih q (by omega) f
        rw [q,ite_eq_left m] at a
        exact ih a (by omega) f

theorem inverse (p : Query) (n y : Nat) : inspect p n 0 y≠none ↔
    ∃ v s, s≤n ∧ walk s v=y ∧ p s v=true := by
  constructor
  · intro h
    cases e : inspect p n 0 y with
    | none => contradiction
    | some a =>
      obtain ⟨s,v⟩ := a
      obtain ⟨t,i,b,u,f⟩ := found e
      rw [Nat.zero_add] at u
      exact ⟨v,i,b,f,u ▸ t⟩
  rintro ⟨v,s,b,f,t⟩ h
  have := missed h b f
  simp [t] at this

end Collatz.Credit
