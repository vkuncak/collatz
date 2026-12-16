import Collatz.StreamCreditRate

/-!
# Knowing when to stop refining

Suppose we increase the allowance from $r$ to $r+1$.
Any newly defeated ordinary winner has a replacement
requiring **exactly** $r+1$ extra rises. Fewer would
have defeated it already. We can therefore bound the
change of the entire table using only ordinary winning
paths. The same geometric series now gives an error
bound for truncating the allowance.

At odds two with $W_d$ the usual surviving mass, the
additional mass lost between $r$ and **any** larger finite
allowance is at most
$
               \frac{200}{3}(0.97)^{r+1}W_d .
$
This guarantee is about mass. A rare case omitted by
a truncated test may still be important to a convergence
proof. The book's [statement index](results.html#r-credit-tail)
also gives the bound for ordinary counts.

**Open question.** Can we pass from full periods to
intervals that are exponentially shorter than a period,
retaining the same exponent?
-/

namespace Collatz.Credit

open Multiplier

theorem full_cost {d r x : Nat} (b : x<stride d (r+1))
    (a : ¬byRises d r x) (p : byRises d (r+1) x) :
    ∃ i v, Link d (r+1) x i (r+1) v := by
  obtain ⟨v,s,e,w,l,_,k,h⟩ := backup (ordinary a) (r+1)
  have g : Wins v s x d := by
    rcases w with ⟨rfl,rfl⟩|w
    · simp only [Nat.add_sub_cancel_left] at h
      contradiction
    exact w
  have t : oddCount d x+r<oddCount s v :=
    Nat.lt_of_not_ge fun z => a ⟨v,s,z,e,g⟩
  have f : oddCount s v=oddCount d x+(r+1) := by omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨i,v,?_,Nat.le_refl _,e,f,within b (Nat.le_refl _) e f,?_⟩
  · have y : 3^oddCount d x*2^(d+i)≤3^oddCount (d+i) v*2^d :=
      by unfold Wins Prefer at g;omega
    rw [f,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,
      Nat.mul_right_comm (3^oddCount d x) (3^(r+1))] at y
    exact Nat.le_of_mul_le_mul_left y
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))
  rwa [f,Nat.add_sub_add_left] at h

end Collatz.Credit
