import Collatz.InverseCertificate
import Collatz.WrapBudget

/-!
# Can a smaller start enter the same machine path?

A separate [exact calculation](Chapter56.html) scores
paths to a given destination $y$. Can it help check
the unsigned loop? Suppose $x$ is the **least** 64-bit
start whose program never exits (`Competitor.Least`).
It might only enter a cycle later. Every starting word
which reaches any state on its path must be at least
$x$ (`Competitor.Least.minimal`).

Let $R_j(y)$ be the best integer score of an **exact**
path to $y$ with at most $j$ odd steps (`Competitor.reward`).
It is at least zero. A maximizing witness with $s$ steps
and $a$ odd has at most $d=\lfloor27767j/47468\rfloor$
even steps. Reading it backwards, only the inverses of
even steps can increase the value. Hence every entry
is at most $2^d y$ (`Competitor.path_bound`).

If $2^d y<2^{63}$ (`Competitor.room`), this entire
exact route works on the machine as well (`Competitor.agrees`).
In particular $R_j(x)=0$ whenever it fits and $j\le75235$
(`Competitor.Least.initial`).
-/

namespace Collatz.Competitor

open Wrap WordGrowth

def Least (x : Nat) : Prop := ¬Stops 64 x ∧ ∀ v < x, Stops 64 v

variable {v x i j s t p : Nat}

theorem shift (h : Stops 64 v) (s : Nat) : Stops 64 (orbit (step 64) s v) := by
  induction s generalizing v with
  | zero => exact h
  | succ s ih =>
    apply ih (v:=step 64 v)
    obtain ⟨i,e⟩ := h
    cases i with
    | zero =>
      change v ≤ 1 at e
      rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;> exact ⟨1,by decide⟩
    | succ i => exact ⟨i,e⟩

theorem Least.first (m : Least x) (t : Nat) : x ≤ orbit (step 64) t x := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨u,e⟩ := m.2 _ l
  exact m.1 ⟨t+u,by rwa [orbit_add]⟩

theorem Least.size (m : Least x) : x < 2^63 :=
  Nat.lt_of_le_of_lt (m.first 1) lower

theorem Least.minimal (m : Least x)
    (e : orbit (step 64) s v=orbit (step 64) t x) : x ≤ v := by
  apply Nat.le_of_not_gt
  intro l
  have a := shift (m.2 v l) s
  rw [e] at a
  obtain ⟨i,h⟩ := a
  exact m.1 ⟨t+i,by rwa [orbit_add]⟩

theorem source (e : walk s v=x) : v ≤ 2^(s-oddCount s v)*x := by
  have h := split_count s v
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (oddCount s v))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega : oddCount s v≤s),← e]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    (TwoSided.backward s v)

theorem path_bound (e : walk s v=x) (l : i≤s) :
    walk i v ≤ 2^(s-oddCount s v)*x := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have r : walk u (walk i v)=x := (orbit_add ..).symm.trans e
  have h := split_count i v
  rw [oddCount_add]
  exact Nat.le_trans (source r) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

def room (p x : Nat) : Prop := 2^(27767*p/47468)*x < 2^63

theorem agrees (e : walk s v=x) (c : 47468*(s-oddCount s v) ≤ 27767*p)
    (fit : room p x) : orbit (step 64) s v=x := by
  have u : s-oddCount s v ≤ 27767*p/47468 := by omega
  suffices ∀ i ≤ s, orbit (step 64) i v = walk i v from (this s (Nat.le_refl _)).trans e
  intro i l
  induction i with
  | zero => rfl
  | succ i ih =>
    have q := Nat.lt_of_le_of_lt (path_bound e l)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u)) fit)
    rw [orbit_succ,ih (by omega)]
    rw [walk,orbit_succ] at q ⊢
    exact Nat.mod_eq_of_lt q

theorem Least.initial (m : Least x) (cap : p ≤ 75235) (fit : room p x) :
    reward p x=0 := by
  apply Nat.eq_zero_of_not_pos
  intro a
  have pos : 0<x := Nat.lt_of_le_of_lt (Nat.zero_le _) (lower_limit m.1 0)
  obtain ⟨v,s,_,h,e,d⟩ := preimage pos cap a
  exact Nat.not_lt_of_ge (m.minimal (t:=0) (agrees e d fit)) h

end Collatz.Competitor
