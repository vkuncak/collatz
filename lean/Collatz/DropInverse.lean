import Collatz.DropPeak
import Collatz.SameSource
import Collatz.CoefficientSearch

/-!
# A short list solves two inverse problems

The drop certificate can answer a question about starts of
**unrestricted** size. Fix the target $H$ and a deadline $n$.
We want the least input (`Multiplier.leastInput`) and a path
with the largest multiplier $3^h/2^t$ by that date
(`Multiplier.AtProfile`). Here $h$ counts odd inputs.

A best multiplier cannot drop below its start along the way
(`DropScan.no_drop`). A dropping prefix has multiplier strictly
below one. Deleting it improves the product and saves time.
Thus if the best visit starts in our interval, it must be
listed. The least visit also has a listed representative,
by following drops as in the preceding proof.

Why should the best visit start in the interval?
A known visit from $x$ in $t$ steps puts **every** maximizing
start below or at $x+\lfloor t/3\rfloor$, by
`Multiplier.estimate_le` and `Multiplier.AtProfile.le_start`.
Check this upper bound against the cutoff. If one eligible
listed visit wins both comparisons against the other eligible
pairs (`DropScan.Dominates`), it solves both inverse problems
globally (`DropScan.Certified.inverse`).
-/

namespace Collatz.DropScan

open Multiplier

variable {p : Target} {x N y t n j : Nat}

theorem no_drop (a : AtProfile n y x t) (l : j ≤ t) : x ≤ walk j x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have e : walk k (walk j x) = y := (orbit_add T _ _ _).symm.trans a.2.1
  have f := a.comparison (Nat.le_trans (Nat.le_add_left _ _) a.1) e
  rw [Nat.pow_add,oddCount_add,Nat.pow_add,Nat.mul_comm (3^oddCount j x),
    Nat.mul_assoc,← Nat.mul_assoc] at f
  apply Nat.le_of_not_lt
  intro u
  have g := Nat.mul_lt_mul_of_pos_left (WordComparison.drops u)
    (Nat.pow_pos (by decide) : 0 < 3^oddCount k (walk j x))
  have r := Nat.mul_lt_mul_of_pos_right g (Nat.two_pow_pos k)
  rw [Nat.mul_assoc] at r
  exact Nat.not_lt_of_ge f r

theorem Certified.best (h : Certified p N) (high : 2 < p.high) (size : x ≤ N)
    (a : AtProfile n p.high x t) : (x,t) ∈ p.visits := by
  have g : 1 < x := Nat.lt_of_not_ge fun s => by
    have q := low_rows (show x ≤ 2 by omega) t
    rw [a.2.1] at q
    omega
  obtain ⟨j,_,d,u⟩ := h _ g size
  have l : t < j := Nat.lt_of_not_ge fun r => Nat.not_lt_of_ge (no_drop a r) d
  rcases u t l with v|⟨_,m⟩
  · rw [a.2.1] at v; omega
  exact m

def Dominates (p : Target) (n x t : Nat) : Prop :=
  ∀ v ∈ p.visits, v.2 ≤ n → x ≤ v.1 ∧
    3^oddCount v.2 v.1*2^t ≤ 3^oddCount t x*2^v.2

theorem Certified.inverse (h : Certified p N) (high : 2 < p.high)
    (size : x+t/3 ≤ N) (hit : walk t x = p.high) (l : t ≤ n)
    (g : Dominates p n x t) :
    leastInput n p.high = x ∧ AtProfile n p.high x t := by
  have a := Nat.le_trans (estimate_le l hit) size
  constructor
  · obtain ⟨i,b,u⟩ := (least_spec n p.high).1
    obtain ⟨z,r,s,q,m,d,_,_⟩ := h.visit high (Nat.le_trans (input_bounds _ _).1 a) u
    exact Nat.le_antisymm (input_le l hit) (Nat.le_trans (g (z,r) m (show r ≤ n by omega)).1 q)
  obtain ⟨v,s,e⟩ := profile_attained n p.high
  have f : AtProfile n p.high v s := e
  exact f.of_reverse l hit (g (v,s) (h.best high (Nat.le_trans f.le_start a) f) f.1).2

end Collatz.DropScan
