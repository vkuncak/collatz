import Collatz.WidthCompare
import Collatz.QuietPeak

/-!
# Finding an expanding lap

Return now to the **exact** shortcut on positive
integers. Suppose bit $B$ stays zero. The low
$B+1$ bits then follow $W_{B+1}$ in just $2^B$
states. A sufficiently high exact gain must come
from an expanding machine lap. Here is a direct
proof that avoids estimating a product over a
long cycle.

Take the first exact value $y$ above $3^{2^B}x$.
Even doubling at each step would take more
than $2^B$ steps. The first $2^B+1$ remainders
contain a repeat. Call the period $p$. All later
remainders follow that lap, so the last $p$ steps
also form a lap in the low bits (`Twelve.crossing`).

Write $z$ for the exact value at the start of
those last steps and $h$ for the odd count. Then
$z<y$ and $3^p<y$. Keeping the contribution
of the starting value separate from the
additions gives (`Twelve.upper`)
$$
                    2^p(y+1)\le3^h z+3^p .
$$
If $2^p\ge3^h$, parity makes the difference
at least one. The left side would be larger
than $(3^h+1)y$ and the right side smaller.
Thus $3^h>2^p$ (`Twelve.expands`). We chose
a very large sufficient threshold to make the
proof independent of any analytic estimate.
-/

namespace Collatz.Twelve

open Digit Wrap Overflow Width ResidueProduct

variable {B b t x p y : Nat}

theorem upper (p x : Nat) : 2^p*(walk p x+1) ≤ 3^oddCount p x*x+3^p := by
  induction p generalizing x with
  | zero => simp [walk,orbit,oddCount]
  | succ p ih =>
    have l : 2*T x ≤ 3^(x%2)*x+1 := by
      by_cases s : x%2=0
      · rw [s,T,ite_eq_left s,Nat.pow_zero];omega
      rw [show x%2=1 by omega,T,ite_eq_right s,Nat.pow_one];omega
    have v := Nat.mul_le_mul_left (3^oddCount p (T x)) l
    have a := Nat.pow_le_pow_right (by decide : 0<3)
      (show oddCount p (T x) ≤ p by have := WordGrowth.split_count p (T x);omega)
    rw [Nat.mul_left_comm _ 2,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc (3^oddCount p (T x)),
      Nat.mul_comm _ (3^(x%2)),← Nat.pow_add] at v
    have q := ih (T x)
    rw [oddCount,show walk (p+1) x=walk p (T x) by rfl,
      Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ']
    omega

theorem expands (l : 0<p) (h : x<walk p x) (g : 3^p<walk p x) :
    2^p<3^oddCount p x := by
  apply Nat.lt_of_not_ge
  intro k
  have a : 3^oddCount p x%2=1 := WordGrowth.odd_three_pow _
  have e : 2^p%2=0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    rw [Nat.pow_succ]
    omega
  have c := Nat.mul_le_mul_right (walk p x) (by omega : 3^oddCount p x+1≤2^p)
  have d := Nat.mul_le_mul_left (3^oddCount p x) (Nat.le_of_lt h)
  have f := upper p x
  rw [Nat.add_mul,Nat.one_mul] at c
  have f' := Nat.le_trans (Nat.mul_le_mul_left (2^p) (Nat.le_succ (walk p x))) f
  omega

theorem crossing (s : 0<x) (z : ZeroRun B t x) (g : 3^(2^B)*x<walk t x) :
    ∃ i p, 0<p ∧ p≤2^B ∧ i+p≤t ∧
      orbit (machine B) p (walk i x%2^(B+1))=walk i x%2^(B+1) ∧
      2^p<3^oddCount p (walk i x) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have u : 2^B≤t := by
      apply Nat.le_of_not_gt
      intro a
      have v := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) t)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt a))
      exact Nat.not_le_of_gt g (Nat.le_trans (Quiet.doubles t x) (Nat.mul_le_mul_right _ v))
    obtain ⟨i,_,p,l,f,r⟩ := Quiet.early_cycle (Quiet.quiet_low z)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i+p≤t)
    by_cases k : 3^(2^B)*x<walk (i+j) x
    · obtain ⟨a,b,d,e,m,w⟩ := ih (i+j) (by omega) (z.shorter (by omega)) k
      exact ⟨a,b,d,e,by omega,w⟩
    have q := (rotated r j).1
    unfold machine at q
    rw [← orbit_add _ i j,← z.trace (i+j) (by omega)] at q
    refine ⟨i+j,p,l,by omega,by omega,q,expands l ?_ ?_⟩
    · rw [walk,← orbit_add,show i+j+p=i+p+j by omega]
      exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt k) g
    rw [walk,← orbit_add,show i+j+p=i+p+j by omega]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : p≤2^B))
      (Nat.le_mul_of_pos_right _ s)) g

end Collatz.Twelve
