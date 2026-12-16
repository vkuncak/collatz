import Collatz.StreamOvershoot

/-!
# Read a smaller integer from the overshoot

The next test concerns only $r$ with $3r<L$. Suppose every
such $r$ has a coefficient contraction by time $J<k$. For
$r=0$ it happens at the first step. If
$$
                    L+J\le 3\cdot 2^{k-J},
$$
then the walk from $2^k+r$ returns strictly below $2^k$
by time $J$.

Indeed at the first contraction $j$ of $r$, the price estimate
gives $3T^j(r)<3r+j<L+J$. Restoring the leading bit adds
$2^{k-j}3^{h_j}$ to the output. This is at most
$2^k-2^{k-j}$ because $3^{h_j}<2^j$ and both are integers.
The small part fits in the space left by the high part.
-/

namespace Collatz.Overshoot

open WordGrowth Coverage

def Small (L J : Nat) := ∀ r, 3*r<L → Contracts J r

def Returns (k L J : Nat) := ∀ r, 3*r<L →
  ∃ j, 0<j ∧ j≤J ∧ walk j (r+2^k)<2^k

variable {x i k L J r : Nat}

theorem restore (hit : First r i) (low : i≤k) (fit : 3*r+i≤3*2^(k-i)) :
    walk i (r+2^k)<2^k := by
  have small : walk i r<2^(k-i) := by have := hit.price; omega
  have split : 2^k=2^i*2^(k-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le low]
  rw [split,(walk_lift _ _ _).1]
  have w := Nat.mul_le_mul_right (2^(k-i)) hit.1
  rw [Nat.succ_mul] at w
  omega

theorem restart (bits : J≤k) (room : L+J≤3*2^(k-J)) (small : Small L J) :
    Returns k L J := by
  intro r fit
  obtain ⟨i,le,hit⟩ := first (small _ fit)
  refine ⟨i,hit.pos,le,restore hit (by omega) ?_⟩
  have := Nat.pow_le_pow_right (by decide : 0<2) (show k-J≤k-i by omega)
  omega

theorem below (xlo : x<2^k) (l : i≤L) (hit : First x i)
    (back : Returns k L J) :
    ∃ s, 0<s ∧ s≤i+J ∧ walk s x<2^k := by
  by_cases done : walk i x<2^k
  · exact ⟨i,hit.pos,by omega,done⟩
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt done)
  rw [Nat.add_comm] at e
  have := hit.price
  obtain ⟨j,p,h,u⟩ := back r (by omega)
  exact ⟨i+j,by omega,by omega,by rw [walk,orbit_add,show orbit T i x=r+2^k from e]; exact u⟩

/-!
# Can the short delay contain a new record?

During the wait for a return, there are strictly fewer than
$J$ steps after the overshoot. Starting below $2^{k+1}$, even
the fastest possible climb of $u\le k-2$ steps cannot reach
$3^k$. But $3^k-1$ was reached from $2^k-1$ at time $k$.
So any record later than time $k$ cannot be set during this wait.
-/

theorem scale {d : Nat} (big : 2≤d) : 2*2^d≤3^d := by
  induction big with
  | refl => decide
  | @step d _ ih => rw [Nat.pow_succ,Nat.pow_succ]; omega

theorem brief {u : Nat} (fit : x<2*2^k) (short : u+2≤k) :
    walk u x<3^k := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^u)
  have e : k=u+(k-u) := (Nat.add_sub_of_le (by omega)).symm
  have f : 2^k=2^u*2^(k-u) := by rw [← Nat.pow_add,← e]
  have g : 3^k=3^u*3^(k-u) := by rw [← Nat.pow_add,← e]
  have y := Nat.mul_le_mul_left (3^u) fit
  have z := scale (d:=k-u) (by omega)
  have s := Nat.mul_le_mul_left (2^u*3^u) z
  have bound : 3^u*(2*2^k)≤2^u*3^k := by
    rw [f,g]
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using s
  have le := Nat.le_trans (PeakTail.envelope x u) (Nat.le_trans y bound)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.two_pow_pos _)) le

end Collatz.Overshoot
