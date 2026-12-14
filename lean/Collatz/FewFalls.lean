import Collatz.OneFall

/-!
# What can a long climb hide?

The last theorem counted many isolated heights in **fixed**
neighborhoods. For much higher peaks we want to rule out a rival
even in a window that grows with time. We start with a fact about
any one trajectory. It bounds what a small error in a divisibility
test can do when there are few falls.

Track $z=x+1$. On a rise $z$ becomes $3z/2$. On a fall it becomes
$(z+1)/2$. Suppose $Q$ is odd and positive. Compare $Qz$ with a
multiple $2^n A$. Allow an error at most $2^m$ in either direction,
also assuming $Q\le 2^m$ (`Neighbors.closeTo`).

**Theorem.** Suppose $n$ shortcut steps from $x$ use at most $F$
falls. If
$$
 n\ge(2^{F+1}-1)(m+1),
$$
the endpoint satisfies the exact equation
$$
 Q(T^n(x)+1)=3^h A
$$
where $h$ counts the rises. Also $Qz\le 2^n A$. Thus even a tiny
**positive** error is impossible under these conditions.

## The length needed for this argument

If the first $r$ steps are rises and the next step a fall,
$2^r$ divides both terms in the comparison. The terms differ
because their quotients have opposite parity. Hence $r\le m$.
After this fall the new error is at most $2^{2m+1}$. Reserve
$m+1$ steps for the first block and double the allowance in
each later block. This explains the length (`Neighbors.span`).
-/

namespace Collatz.Neighbors

open WordGrowth

def closeTo (m p q : Nat) : Prop := p ≤ q+2^m ∧ q ≤ p+2^m

def span (F m : Nat) := (2^(F+1)-1)*(m+1)

theorem span_zero (m : Nat) : span 0 m = m+1 := by simp [span]

theorem span_step (F m : Nat) : span (F+1) m = m+1+span F (2*m+1) := by
  have h := Nat.two_pow_pos (F+1)
  unfold span
  rw [Nat.pow_succ 2 (F+1), show 2^(F+1)*2-1 = 1+(2^(F+1)-1)*2 by omega,
    Nat.add_mul,Nat.one_mul,Nat.mul_assoc,show 2*(m+1) = 2*m+1+1 by omega]

theorem span_pos (F m : Nat) : m < span F m := by
  cases F with
  | zero => rw [span_zero]; omega
  | succ f => rw [span_step]; omega

theorem close_multiple {m n b c : Nat} (p : closeTo m (2^n*b) (2^n*c))
    (big : m<n) : b=c := by
  have a := Nat.pow_lt_pow_right (by decide : 1<2) big
  unfold closeTo at p
  by_cases lt : b<c
  · have h := Nat.mul_le_mul_left (2^n) lt
    rw [Nat.mul_succ] at h
    omega
  by_cases gt : c<b
  · have h := Nat.mul_le_mul_left (2^n) gt
    rw [Nat.mul_succ] at h
    omega
  omega

theorem close_first {x m n Q A r w : Nat} (f : x+1=2^r*w)
    (o : w%2=1) (q : Q%2=1)
    (p : closeTo m (Q*(x+1)) (2^n*A)) (early : r<n) : r≤m := by
  apply Nat.le_of_not_gt
  intro big
  let b := n-r-1
  rw [f,Nat.mul_left_comm Q,show n=r+(b+1) by unfold b; omega,
      Nat.pow_add,Nat.mul_assoc] at p
  have u := close_multiple p big
  have v : (Q*w)%2=1 := by rw [Nat.mul_mod,q,o]
  rw [u,Nat.pow_succ',Nat.mul_assoc] at v
  omega

theorem close_scale {m r p q : Nat} (small : r≤m)
    (b : closeTo m (2^r*p) (2^r*q)) :
    closeTo (2*m) (3^r*p) (3^r*q) := by
  have u : 3^r*2^m ≤ 2^r*2^(2*m) := by
    have l := Nat.pow_le_pow_left (by decide : 3≤4) r
    apply Nat.le_trans (Nat.mul_le_mul_right _ l)
    rw [show 4 = 2^2 from rfl,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have aux (p q : Nat) (h : 2^r*p ≤ 2^r*q + 2^m) :
      3^r*p ≤ 3^r*q + 2^(2*m) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
    rw [Nat.mul_add,Nat.mul_left_comm (2^r) (3^r),Nat.mul_left_comm (2^r) (3^r)]
    have hh := Nat.mul_le_mul_left (3^r) h
    rw [Nat.mul_add] at hh
    omega
  exact ⟨aux _ _ b.1,aux _ _ b.2⟩

theorem close_after {x r m Q w b A : Nat} (f : x+1=2^r*w)
    (o : w%2=1) (small : r≤m) (hq : Q≤2^m)
    (p : closeTo m (Q*(x+1)) (2^(r+1+b)*A)) :
    closeTo (2*m+1) (Q*(walk (r+1) x+1)) (2^b*(3^r*A)) := by
  rw [f,Nat.mul_left_comm Q,show r+1+b=r+(b+1) by omega,
      Nat.pow_add,Nat.mul_assoc] at p
  have c := close_scale small p
  have d : 2*(Q*(walk (r+1) x+1)) = 3^r*(Q*w)+Q := by
    rw [Nat.mul_left_comm 2 Q,(after_first f o).2,Nat.mul_add,Nat.mul_one,
      Nat.mul_left_comm Q]
  rw [Nat.mul_left_comm (3^r) (2^(b+1)),Nat.pow_succ',Nat.mul_assoc] at c
  have h : Q ≤ 2^(2*m) :=
    Nat.le_trans hq (Nat.pow_le_pow_right (by decide) (by omega))
  unfold closeTo at *
  rw [Nat.pow_succ]
  omega

/-!
## Turning a near multiple into an exact equation

If there is no fall, $2^n$ divides $x+1$, so the initial error
must already be zero. Otherwise remove the initial rises and
the first fall. The comparison after that fall has the same
form, with $A$ replaced by $3^r A$ and one fewer fall available.
The multiplication by $3^r$ accounts for the removed rises.
-/

theorem few_exact {n x F m Q A : Nat} (q : Q%2=1) (small : Q≤2^m)
    (p : closeTo m (Q*(x+1)) (2^n*A)) (long : span F m ≤ n)
    (few : falls n x ≤ F) : Q*(walk n x+1) = 3^oddCount n x*A := by
  by_cases none : falls n x = 0
  · obtain ⟨w,f⟩ := (no_falls _ _).mp none
    rw [f,Nat.mul_left_comm Q] at p
    have h := close_multiple p (Nat.lt_of_lt_of_le (span_pos F m) long)
    have c := split_count n x
    rw [odd_run_shift f,Nat.mul_left_comm Q,h,show oddCount n x = n by omega]
  obtain ⟨r,w,f,o⟩ := split_twos_odd (by omega : 0<x+1)
  have early : r<n := by
    apply Nat.lt_of_not_ge
    intro le
    exact none ((no_falls _ _).mpr (Nat.dvd_trans (Nat.pow_dvd_pow _ le) ⟨w,f⟩))
  have er := close_first f o q p early
  let b := n-r-1
  have back : n=r+1+b := by unfold b; omega
  rw [back] at few p long ⊢
  have one := (after_first f o).1
  rw [falls_add,one] at few
  cases F with
  | zero => omega
  | succ F =>
    rw [span_step] at long
    have more : Q ≤ 2^(2*m+1) :=
      Nat.le_trans small (Nat.pow_le_pow_right (by decide) (by omega))
    have next := few_exact (F:=F) q more (close_after f o er small p) (by omega) (by omega)
    have c := split_count (r+1) x
    rw [show walk (r+1+b) x = walk b (walk (r+1) x) from orbit_add _ _ _ _,
      next,oddCount_add,show oddCount (r+1) x = r by omega,
      Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^r)]
termination_by F

theorem few_side {n x F m Q A : Nat} (q : Q%2=1) (small : Q≤2^m)
    (p : closeTo m (Q*(x+1)) (2^n*A)) (long : span F m ≤ n)
    (few : falls n x ≤ F) : Q*(x+1) ≤ 2^n*A := by
  have h := Nat.mul_le_mul_left Q (shifted_lower n x)
  rw [Nat.mul_add,Nat.mul_left_comm Q (3^_),Nat.mul_left_comm Q (2^_),
    few_exact q small p long few,Nat.mul_left_comm (2^n)] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=oddCount n x))
  omega

end Collatz.Neighbors
