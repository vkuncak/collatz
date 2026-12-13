import Collatz.LastEight

/-!
# A sharp comparison without equal balance

Let the rival have $r\ge3$ more rises than the reference. Keep the
same endpoint and the same number of visits from section starts
(`Spread.VisitPair`). As usual the reference has two rises before
each fall (`Spread.Spaced`). We can now combine the estimate at six
extra falls with the exact eight-step test. The result compares
**all durations** at once,
$$
 u\ge t+r+5,\qquad
 \left(\frac32\right)^r(y+1)\ge 32x+35.
$$
Equality in time is equivalent to equality in size. At $r=5$ the
two bounds give the equal-balance example in Chapter 11. At $r=9$
the size on the right first allows a smaller integer start.

This explains the fourteen extra steps in the opening example.
Any rival from a lower section value that matches the endpoint
and visits needs at least nine more rises and at least five more
falls (`Spread.smaller_gap`).
-/

namespace Collatz.Spread

open VisitPieces WordGrowth

theorem surplus_gap {x t y u r : Nat} (p : Spaced t x) (v : VisitPair x t y u)
    (hr : 3≤r) (h : oddCount u y=oddCount t x+r) :
    (u=t+(r+5) ∧ 3^r*(y+1)=2^r*(32*x+35) ∧ block t x=3 ∧ early (t-3) (walk 3 x)) ∨
    (t+(r+6)≤u ∧ 2^r*(32*x+35)<3^r*(y+1)) := by
  have gt : t<u := by
    by_cases g : t<u
    · exact g
    have full := oddCount_add (t-u) u x
    rw [Nat.sub_add_cancel (show u≤t by omega)] at full
    have := (earlier p.safe (by omega) v.endpoint).1
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt gt)
  by_cases lo : m≤r+5
  · obtain ⟨a,b⟩ := v.five_or_less p hr lo h
    exact .inl ⟨by omega,b⟩
  have big : 26<x := by have := v.big p (by omega); omega
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (show r≤m by omega)
  exact .inr ⟨by omega,p.safe.six_falls big (v.far p (by omega) h) v.endpoint h (by omega)⟩

private theorem eight_or_less {r : Nat} (small : r≤8) : 3^r≤32*2^r := by
  have f : ∀ i : Fin 9, 3^i.val≤32*2^i.val := by decide
  exact f ⟨r,by omega⟩

theorem smaller_gap {x t y u : Nat} (p : Spaced t x) (v : VisitPair x t y u)
    (less : y<x) :
    oddCount t x+9≤oddCount u y ∧ falls t x+5≤falls u y ∧ t+14≤u := by
  obtain ⟨long,more⟩ := v.rise_surplus p less
  obtain ⟨r,c⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt more)
  obtain ⟨s,g,_⟩ := (optimal p.safe).1 (walk (u-t) y)
    (by unfold walk; rw [← orbit_add,Nat.sub_add_cancel (Nat.le_of_lt long)]; exact v.endpoint)
  have pre := oddCount_add (u-t) t y
  rw [Nat.sub_add_cancel (Nat.le_of_lt long)] at pre
  have := split_count (u-t) y
  obtain ⟨f,time⟩ := Nat.exists_eq_add_of_le (show t+r≤u by omega)
  rw [Nat.add_assoc] at time
  have hr : 3≤r := by
    rw [time] at v c
    exact v.at_least_three p less c
  have summary : t+(r+5)≤u ∧ 2^r*(32*x+35)≤3^r*(y+1) := by
    rcases surplus_gap p v hr c with a|a <;> omega
  have need : 9≤r := by
    by_cases l : 9≤r
    · exact l
    have bound := Nat.mul_le_mul (eight_or_less (show r≤8 by omega)) (show y+1≤x by omega)
    have lt : 32*2^r*x<2^r*(32*x+35) := by
      rw [Nat.mul_comm 32,Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    omega
  have := split_count t x
  have := split_count u y
  omega

end Collatz.Spread
