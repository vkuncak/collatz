import Collatz.StreamLastRise

/-!
# Chapter overview

We have a program that can ask for more ternary digits
when comparing two paths. Which digits change the answer?
We will use the [table of ordinary winners](Chapter19.html)
as a tree. An address is the low ternary digits of an
endpoint, one digit per rise. A node is occupied when it
carries an ordinary winner (`Multiplier.Loss` is false).

Along an address the occupied nodes form a sequence of
strict improvements. The next occupied node records
exactly how many more rises and steps it takes to
overturn the current winner. The gaps between dates and
depths obey an arithmetic rule (`Credit.Calendar`).
-/

/-!
# At most one date per extra digit

Suppose a rival wins with $j>0$ extra rises but we
would have survived with just $j-1$. If the rival
takes $i$ extra steps, we must have
$$
               2\cdot3^{j-1}\le 2^i<3^j.
$$
The upper bound is the win. A tie with more rises
is impossible. For the lower bound cut off the
beginning of the rival through its first rise. It
uses at least one fewer step, and now it cannot win.

The interval for $i$ has width $\log_2 3-1<1$.
For instance $j=1,2,4$ give $i=1,3,6$ respectively.
At $j=3$ there is no power of two between 18 and 27.
Thus **the third extra rise never changes a decision**
in this test, regardless of the observation date.
-/

namespace Collatz.Credit

open Multiplier

def Calendar (i j : Nat) := 0<j ∧ 2*3^(j-1)≤2^i ∧ 2^i<3^j

instance (i j : Nat) : Decidable (Calendar i j) := by unfold Calendar;infer_instance

variable {d x v i j s r : Nat}

theorem Calendar.time (p : Calendar i j) : 0<i := by
  have u : 0<3^(j-1) := Nat.pow_pos (by decide)
  have l := p.2.1
  cases i with
  | zero => rw [Nat.pow_zero] at l;omega
  | succ i => exact Nat.succ_pos _

theorem high {k : Nat} (a : i<k) (p : Calendar i j) : 3^j<2^k := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) a
  rw [Nat.pow_succ] at h
  have e : 3^j=3^(j-1)*3 := by
    rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel p.1]
  have u : 0<3^(j-1) := Nat.pow_pos (by decide)
  have := p.2.1
  omega

theorem Calendar.unique {k : Nat} (p : Calendar i j) (q : Calendar k j) : i=k := by
  rcases Nat.lt_trichotomy i k with l|l|l
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt q.2.2) (high l p))
  · exact l
  exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt p.2.2) (high l q))

theorem Calendar.rises {k : Nat} (p : Calendar i j) (q : Calendar i k) : j=k := by
  have b (a b : Nat) (h : a<b) (l : Calendar i a) (g : Calendar i b) : False := by
    have := Nat.pow_le_pow_right (by decide : 0<3) (show a≤b-1 by omega)
    have := g.2.1
    have := l.2.2
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => b _ _ h q p)
    (Nat.le_of_not_gt fun h => b _ _ h p q)

theorem strict_ratio (t : 0<i) (a : 2^i≤3^j) : 2^i<3^j := by
  have w := WordGrowth.odd_three_pow j
  cases i with
  | zero => omega
  | succ i => rw [Nat.pow_succ] at a ⊢;omega

theorem must_fit (p : ¬byRises d r x) (e : walk (d+i) v=walk d x)
    (b : oddCount (d+i) v=oddCount d x+(r+1)) (w : Wins v (d+i) x d) :
    Calendar i (r+1) := by
  have l : 0<i := Nat.lt_of_not_ge fun g =>
    ordinary p ((loss_iff_deadline ..).mpr ⟨v,d+i,by omega,e,w⟩)
  have a : 2^i≤3^(r+1) := by
    have y : 3^oddCount d x*2^(d+i)≤3^oddCount (d+i) v*2^d :=
      by unfold Wins Prefer at w;omega
    rw [b,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,
      Nat.mul_right_comm (3^oddCount d x) (3^(r+1))] at y
    exact Nat.le_of_mul_le_mul_left y
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))
  refine ⟨Nat.succ_pos r,?_,strict_ratio l a⟩
  change 2*3^r≤2^i
  apply Nat.le_of_not_gt
  intro g
  obtain ⟨u,s,t,q,y⟩ := trim (show oddCount d x+r<oddCount (d+i) v by omega)
  refine p ⟨u,s,Nat.le_of_eq q,y.trans e,Or.inl ?_⟩
  rw [q,Nat.pow_add,Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have k := Nat.pow_le_pow_right (by decide : 0<2) t
  rw [Nat.pow_succ,Nat.pow_add] at k
  have z := Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos d)
  rw [show 2^d*(2*3^r)=(3^r*2^d)*2 by ac_rfl] at z
  omega

end Collatz.Credit
