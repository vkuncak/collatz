import Collatz.DropClock
import Collatz.DropTree

/-!
# From the first drop to all time

Suppose every row passes (`DropScan.Certified`). To bound an
arbitrary entry in the infinite table, look up the **first**
occurrence of the same height (`FirstRows.first_of`). That
visit has to precede the drop of its own row. We know the
bound there, which suffices for the original entry.
This gives the all-time bound and the earliest possible date
of a tie (`DropScan.Certified.all_time`).

There is more information in a tie than just its date.
-/

namespace Collatz.DropScan

open FirstRows WordComparison WordGrowth BandRecord

variable {p : Target} {N x t i k : Nat}

def Certified (p : Target) (N : Nat) : Prop := ∀ x, 1 < x → x ≤ N → Safe p x

theorem Certified.deadline (h : Certified p N) : Deadline N p.limit := by
  intro x a l
  obtain ⟨j,e,u,_⟩ := h x a l
  exact ⟨j,e,u⟩

theorem Certified.first (h : Certified p N) (small : N < p.high) (large : 2 ≤ N)
    (a : First T (N+1) i x) : Allowed p i (walk i x) := by
  have s := a.1
  by_cases l : i = 0
  · subst i; exact Or.inl (show x < p.high by omega)
  have u : 1 < x := by
    have e := (a.prefix (by omega : 1 ≤ i)).outside (by decide)
    change N+1 ≤ T x at e
    unfold T at e
    split at e <;> omega
  obtain ⟨j,b,v,f⟩ := h x u (by omega)
  have g : 0 < j := by
    cases j
    · exact False.elim (Nat.lt_irrefl x v)
    · omega
  have r := f i (Nat.lt_of_not_ge fun r => Nat.not_lt_of_ge
    ((a.prefix r).outside g) (Nat.lt_trans v s))
  exact r.imp_right And.left

theorem Certified.all_time (h : Certified p N) (small : N < p.high) (large : 2 ≤ N)
    (size : x ≤ N) (t : Nat) : Allowed p t (walk t x) := by
  obtain ⟨i,y,l,a,b⟩ := first_of (Nat.lt_succ_of_le size) T t
  change walk i y = walk t x at b
  rw [← b]
  rcases h.first small large a with u|⟨e,v⟩
  · exact Or.inl u
  · exact Or.inr ⟨e,Nat.le_trans v l⟩

theorem low_rows (h : x ≤ 2) (t : Nat) : walk t x ≤ 2 := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih => exact ih (by unfold T; split <;> omega : T x ≤ 2)

/-!
## Which row did the work?

Follow the original path. If the tie occurs after a
certified drop, continue from the new, smaller input.
Repeat. A strictly decreasing sequence of positive inputs
must stop. Thus every tie factors through a listed visit
(`DropScan.Certified.visit`). Its start is no larger than
the original start, and the part before the listed visit
is an actual initial segment of the same path.

We also get a statement about $M$ if a witness lies in the
top binary band. Its column sets a strict record (`BandRecord.Fresh`)
and the running maximum stays put (`DropScan.Certified.record`).
-/

theorem Certified.visit (h : Certified p N) (high : 2 < p.high) (size : x ≤ N)
    (hit : walk t x = p.high) :
    ∃ z i s, z ≤ x ∧ (z,i) ∈ p.visits ∧ s+i=t ∧ walk s x=z ∧ walk i z=p.high := by
  induction x using Nat.strongRecOn generalizing t with
  | ind x ih =>
    have a : 1 < x := Nat.lt_of_not_ge fun e => by
      have := low_rows (show x ≤ 2 by omega) t
      omega
    obtain ⟨j,_,v,u⟩ := h x a size
    by_cases l : t < j
    · rcases u t l with g|⟨_,m⟩
      · omega
      exact ⟨x,t,0,Nat.le_refl _,m,Nat.zero_add _,rfl,hit⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [walk,orbit_add] at hit
    obtain ⟨z,i,s,b,m,e,f,g⟩ := ih _ v (by omega) hit
    refine ⟨z,i,j+s,by omega,m,by omega,?_,g⟩
    rw [walk,orbit_add]; exact f

theorem Certified.column (h : Certified p (2^k)) (small : 2^k < p.high)
    (hk : 0 < k) (t : Nat) : Allowed p t (M k t) := by
  obtain ⟨x,s,e⟩ := (maximum hk t).1
  rw [e]
  exact h.all_time small (Nat.pow_le_pow_right (by decide) hk : 2^1 ≤ 2^k)
    (Nat.le_of_lt s.2) t

theorem Certified.record (h : Certified p (2^k)) (small : 2^k < p.high)
    (hk : 0 < k) (size : bits k x) (hit : walk p.first x = p.high) :
    M k p.first = p.high ∧ Fresh k p.first ∧
    ∀ t, runningMax k t = p.high ↔ p.first ≤ t := by
  have a := (maximum hk p.first).2 x size
  rw [hit] at a
  have e : M k p.first = p.high := by
    rcases h.column small hk p.first with g|⟨g,_⟩ <;> omega
  refine ⟨e,?_,?_⟩
  · intro i l
    rw [e]
    rcases h.column small hk i with g|⟨_,g⟩ <;> omega
  intro t
  obtain ⟨⟨i,l,v⟩,u⟩ := running_spec hk t
  have g := h.column small hk i
  constructor
  · intro q
    rcases g with g|⟨_,g⟩ <;> omega
  intro q
  have := u _ q
  rcases g with g|⟨g,_⟩ <;> omega

end Collatz.DropScan
