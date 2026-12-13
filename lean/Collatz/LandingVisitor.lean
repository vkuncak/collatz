import Collatz.ShiftCost
import Collatz.EvenCap
import Collatz.LapArrivals

/-!
# A short visitor to a landing

For a first return from $x$ to $y=L(x)$ in $S$, suppose all shifted inputs on
the way are at least $M>0$. We can construct a positive visitor
$m\equiv3\bmod4$ reaching $y$ in at most $g(x)+1$ steps that satisfies the
preceding scale inequality (`LandingBalance.short_visitor`). The balance
identity supplies enough factors of three.

For $M=1000$, if **every** positive source $m\equiv3\bmod4$ of $y$ satisfies
$3(x+1)\le128(m+1)$, the return has at most twelve even inputs
(`LandingBalance.twelve`). This last hypothesis needs a separate proof in any
application. When short visitors from small sources are ruled out, the
predicate `LandingBalance.protectedAt` states the exact time limit and lower
bound.
-/

namespace Collatz.LandingBalance

/-- Count all even inputs from the starting value up to, but excluding, its landing. -/
def evens (x : Nat) := gap x - oddCount (gap x) x

theorem short_visitor {x M : Nat} (start : InS x) (hit : InS (landing x))
    (pos : 0 < M) (floor : ∀ i, i < gap x → M ≤ walk i x + 1) :
    ∃ m u, 0 < m ∧ m % 4 = 3 ∧ u ≤ gap x + 1 ∧ walk u m = landing x ∧
      9 * (m+1) * (4*M)^evens x < 8 * (x+1) * (3*(M+1))^evens x := by
  let h := oddCount (gap x) x
  let e := evens x
  let r := max 1 (h-e)
  have even : h < gap x := has_even start hit
  have eq : h+e = gap x := Nat.add_sub_of_le (Nat.le_of_lt even)
  have large : 1 ≤ r := Nat.le_max_left _ _
  have time : r+3 ≤ gap x+1 := by
    have := gap_ge_three start
    unfold r
    omega
  have avail : r ≤ weight (landing x) := by
    have b : 2*h + losses (gap x) x = gap x + weight (landing x) :=
      landing_balance start hit
    have := (weight_iff _).mpr hit
    unfold r
    omega
  obtain ⟨w, digits⟩ : 3^(r+2) ∣ 4*landing x+1 :=
    (threes_ge (by omega)).mp (by unfold weight at avail; omega)
  have pw : 0 < w := Nat.pos_of_ne_zero fun z => by
    rw [z,Nat.mul_zero] at digits
    omega
  let m := 2^(r+1)*w - 1
  have div : 4 ∣ 2^(r+1)*w := by
    rw [show r+1 = 2+(r-1) by omega, Nat.pow_add, Nat.mul_assoc]
    exact Nat.dvd_mul_right 4 _
  have nz : 0 < 2^(r+1)*w := Nat.mul_pos (Nat.pow_pos (by decide)) pw
  have src : m+1 = 2^(r+1)*w := by unfold m; omega
  refine ⟨m,r+3,by omega,by omega,time,Arrivals.odd_visitor (r:=r+1) digits src,?_⟩
  have meet : (m+1)*3^(r+2) = 2^(r+1)*(4*landing x+1) := by
    rw [src,digits]
    ac_rfl
  have price : 2^(h+e) * M^e * (landing x+1) ≤ 3^h * (M+1)^e * (x+1) := by
    rw [eq]
    exact shifted_cost floor
  exact scale_cost_meet meet price pos (by unfold r; omega)

/-- No small source can arrive by the indicated deadline. -/
def protectedAt (B x : Nat) : Prop :=
  ∀ m u, 0 < m → u ≤ gap x+1 → walk u m = landing x → B+1 ≤ m

theorem protected_cost {x B : Nat} (start : InS x) (hit : InS (landing x))
    (safe : protectedAt B x) :
    9 * (B+2) * (4*(B+2))^evens x < 8 * (x+1) * (3*(B+3))^evens x := by
  have floor : ∀ i, i < gap x → B+2 ≤ walk i x+1 := by
    intro i hi
    have meet : walk (gap x-i) (walk i x) = landing x := by
      rw [show walk (gap x-i) (walk i x) = walk (i+(gap x-i)) x from
        (orbit_add T i (gap x-i) x).symm, Nat.add_sub_of_le (Nat.le_of_lt hi)]
      rfl
    have := safe _ _ (walk_pos (by unfold InS at start; omega) i) (by omega) meet
    omega
  obtain ⟨m,u,p,_,lt,meet,price⟩ := short_visitor start hit (by omega) floor
  have high := safe m u p lt meet
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9
    (show B+2 ≤ m+1 by omega))) price

open Collatz.Arrivals

variable {n B L a i x p : Nat}

/-- On a simple interval with no new arrivals, two dates of lead time suffice. -/
theorem flat_protected (lead : a+2 ≤ i) (at_i : walk i n = x)
    (eq : missing n L (i+gap x) B = missing n L a B)
    (simple : ∀ s t, a ≤ s → s < t → t ≤ i+gap x+a+L → walk s n ≠ walk t n) :
    protectedAt B x := by
  intro m u pos time meet
  have endpt : walk (i+gap x) n = landing x := by
    rw [show walk (i+gap x) n = walk (gap x) (walk i n) from orbit_add T _ _ _,at_i]
    rfl
  exact protected_of_flat (k := gap x+1) (by omega) eq simple m u pos time
    (meet.trans endpt.symm)

/-- On a first lap, use the period instead of a longer simplicity assumption. -/
theorem lap_protected (c : Lap n p) (lead : a+2 ≤ i) (at_i : walk i n = x)
    (range : i+gap x+L < p)
    (eq : missing n L (i+gap x) B = missing n L a B) : protectedAt B x := by
  intro m u pos time meet
  have endpt : walk (i+gap x) n = landing x := by
    rw [show walk (i+gap x) n = walk (gap x) (walk i n) from orbit_add T _ _ _,at_i]
    rfl
  exact c.flat range eq pos (by omega) (meet.trans endpt.symm)

/-- The merger bound from section minimality is an explicit hypothesis. -/
theorem twelve {x : Nat} (start : InS x) (hit : InS (landing x))
    (floor : ∀ i, i < gap x → 1000 ≤ walk i x+1)
    (minimal : ∀ m u, 0 < m → m % 4 = 3 → walk u m = landing x →
      3*(x+1) ≤ 128*(m+1)) : evens x ≤ 12 := by
  obtain ⟨m,u,p,res,_,meet,price⟩ := short_visitor start hit (by decide) floor
  exact even_cap price (minimal m u p res meet)

end Collatz.LandingBalance
