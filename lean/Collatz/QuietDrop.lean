import Collatz.QuietStops

/-!
# A uniform deadline for a first drop or a set bit

Fix $b>0$. The unsigned loop stops on **all** inputs
if and only if there is some $n$ such that every
positive exact start $x>1$ shows bit $b$ or has a
value **strictly below** $x$ by time $n$
(`Quiet.test_iff`). Time zero counts as an observation
of the digit.

If the machine does not stop, either a small exact
cycle or the growing classes violate every proposed
deadline. For the other direction, suppose the
machine always stops. [Chapter 57](Chapter57.html)
gives $2h\le t+2^b+1$ for the odd count on any
length-$t$ run with bit $b$ clear.

If no drop occurs, all inputs are at least two. An
odd input $u$ must then be at least three and
$2T(u)\le (10/3)u$. Even inputs give $2T(u)=u$.
Since $(10/3)^4<2^7$, a path with endpoint at
least its start must have $4t\le7h$
(`Quiet.demand`). The inequalities together give
$t\le7(2^b+1)$. Thus **one more step** suffices.
-/

namespace Collatz.Quiet

open Digit Overflow

def Test (b n : Nat) : Prop :=
  ∀ x>1, ZeroRun b n x → ∃ i≤n, walk i x<x

variable {b x n t B : Nat}

theorem one_high (h : 1<x) : 2^4*(T x)^4 ≤ 2^(7*(x%2))*x^4 := by
  rw [← Nat.mul_pow]
  by_cases even : x%2=0
  · rw [even,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,T,ite_eq_left even]
    exact Nat.pow_le_pow_left (by omega) _
  rw [show x%2=1 by omega,Nat.mul_one]
  have a : 3*(2*T x) ≤ 10*x := by unfold T;split <;> omega
  have q : (10:Nat)^4≤3^4*2^7 := by decide
  have u := Nat.pow_le_pow_left a 4
  rw [Nat.mul_pow,Nat.mul_pow 10 x] at u
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3^4)
  rw [← Nat.mul_assoc (3^4) (2^7)]
  exact Nat.le_trans u (Nat.mul_le_mul_right _ q)

theorem credit (a : ∀ i<t, 1<walk i x) :
    2^(4*t)*(walk t x)^4 ≤ 2^(7*oddCount t x)*x^4 := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have d := ih (x:=T x) (fun i l => a (i+1) (by omega))
    have u := one_high (x:=x) (a 0 (by omega))
    rw [walk,orbit,oddCount,Nat.mul_succ,Nat.pow_add,Nat.mul_add,Nat.pow_add]
    calc
      _ = 2^4 * (2^(4*t)*(walk t (T x))^4) := by ac_rfl
      _ ≤ 2^4 * (2^(7*oddCount t (T x))*(T x)^4) := Nat.mul_le_mul_left _ d
      _ = 2^(7*oddCount t (T x))*(2^4*(T x)^4) := by ac_rfl
      _ ≤ 2^(7*oddCount t (T x))*(2^(7*(x%2))*x^4) := Nat.mul_le_mul_left _ u
      _ = _ := by ac_rfl

theorem demand (pos : 1<x) (a : ∀ i≤t, x≤walk i x) : 4*t≤7*oddCount t x := by
  have d := credit (t:=t) (x:=x) (fun _ h => Nat.lt_of_lt_of_le pos (a _ (Nat.le_of_lt h)))
  have h := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a _ (Nat.le_refl _)) _)) d
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by omega)))

theorem test_of_score (cap : Missing b 2 1 B) (long : 7*B<n) : Test b n := by
  intro v p z
  apply Classical.byContradiction
  intro no
  have h := demand (t:=n) p (fun i u => Nat.le_of_not_gt (fun l => no ⟨i,u,l⟩))
  have d := cap v (by omega) n z.absent
  omega

theorem all_test (hb : 0<b) (endp : Ends b) : Test b (7*(2^b+1)+1) :=
  test_of_score ((endp.balanced hb).bound hb).missing (Nat.lt_succ_self _)

theorem of_test (small : SmallError b) (a : Test b n) : Ends b := by
  apply Classical.byContradiction
  intro bad
  by_cases w : Wraps b
  · obtain ⟨p,_,q,_,c⟩ := w.families small
    obtain ⟨s,sp,_,f⟩ := c n
    obtain ⟨i,l,g⟩ := a _ (by have := Nat.two_pow_pos (b+1+n);omega) (f 1).2.1
    cases i with
    | zero => exact Nat.lt_irrefl _ g
    | succ k => exact Nat.not_le_of_gt g (Nat.le_of_lt ((f 1).rises (by omega) l))
  obtain ⟨r,h,_,c⟩ := failed_loop w bad
  have z : ZeroRun b n r := fun i _ => by
    rw [bit,Nat.div_eq_of_lt (c i).2]
  obtain ⟨i,_,g⟩ := a r h z
  exact Nat.not_le_of_gt g (c i).1

theorem test_iff (hb : 0<b) (small : SmallError b) :
    Ends b ↔ ∃ n, Test b n :=
  ⟨fun a => ⟨_,all_test hb a⟩,fun ⟨_,a⟩ => of_test small a⟩

theorem explicit_test (hb : 0<b) (small : SmallError b) :
    Ends b ↔ Test b (7*(2^b+1)+1) :=
  ⟨all_test hb,of_test small⟩

end Collatz.Quiet
