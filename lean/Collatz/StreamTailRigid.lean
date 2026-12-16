import Collatz.StreamTailPeriod

/-!
# The constant answer outside a small set of rays

Repeat this argument for the question at $2x$. We have
periodic sequences $G,H$ which agree with $S(3x+1)$ and
$S(2(3x+1))$ respectively for all large $x$. The link
$G(2x+1)=H(3x+2)$ holds for all sufficiently large odd
$x$. By adding multiples of the product of the two odd
periods, we can make any index large and odd, so the link
holds everywhere.

The result of [Chapter 82](Chapter82.html) now makes the
two sequences constant with the same value. This covers
all large starts in class 1 modulo 3, and their doubles.
All large odd starts share their answer with $3x+1$. Any
even unit outside class 1 is twice a number in class 1.
Thus we have covered every sufficiently large integer
prime to three (`Basin.TailStep.units`).
-/

namespace Collatz.Basin

open TwoBases

variable {S g h : Question} {m L : Nat}

theorem extend_link (u : GoodPeriod g) (v : GoodPeriod h)
    (late : ∀ i, L≤i → i%2≠0 → (g (2*i+1) ↔ h (3*i+2))) (x : Nat) :
    g (2*x+1) ↔ h (3*x+2) := by
  obtain ⟨p,s,gp,a,_⟩ := u
  obtain ⟨q,t,hp,b,_⟩ := v
  have odd : p*q%2=1 := by rw [Nat.mul_mod,show p%2=1 by omega,show q%2=1 by omega]
  obtain ⟨j,w,k⟩ : ∃ j, L≤x+j*(p*q) ∧ (x+j*(p*q))%2≠0 := by
    have e := Nat.le_mul_of_pos_right L (Nat.mul_pos s t)
    by_cases z : (x+L*(p*q))%2=0
    · exact ⟨L+1,by rw [Nat.succ_mul L];omega,by rw [Nat.succ_mul L];omega⟩
    exact ⟨L,by omega,z⟩
  have e := late (x+j*(p*q)) w k
  have left : 2*(x+j*(p*q))+1=2*x+1+(2*j*q)*p := by
    rw [Nat.mul_right_comm (2*j) q p,Nat.mul_assoc (2*j),Nat.mul_assoc 2 j]
    omega
  have right : 3*(x+j*(p*q))+2=3*x+2+(3*j*p)*q := by
    rw [Nat.mul_assoc (3*j),Nat.mul_assoc 3 j]
    omega
  rwa [left,right,gp.many,hp.many] at e

theorem TailStep.link (a : TailStep S m L) (r : Regular S) :
    ∃ c : Prop, ∀ x, 2^m*L≤x → (S (1+3*x) ↔ c) ∧ (S (2*(1+3*x)) ↔ c) := by
  let g := third (shiftUp S m L)
  let h := third (shiftUp (Basin.twice S) m (2^m*L))
  have u : GoodPeriod g := a.good r
  have v : GoodPeriod h := a.twice.good r.twice
  have size := Nat.le_mul_of_pos_left L (Nat.two_pow_pos m)
  have first (i) (e : 2^m*L≤i) : g i ↔ S (1+3*i) := a.shift _ (by omega)
  have second (i) (e : 2^m*L≤i) : h i ↔ Basin.twice S (1+3*i) := a.twice.shift _ (by omega)
  have link : ∀ x, g (2*x+1) ↔ h (3*x+2) := by
    apply extend_link (L:=2^m*L) u v
    intro i b t
    rw [first _ (by omega),second _ (by omega),
      show 1+3*(2*i+1)=2*(3*i+2) by omega,Nat.add_comm 1]
    exact a.twice.odd (x:=3*i+2) (by omega) (by omega)
  obtain ⟨_,_,_,_,_,f⟩ := (show GoodPeriod g from u)
  obtain ⟨_,_,_,_,_,b⟩ := (show GoodPeriod h from v)
  exact ⟨h 0,fun x p => ⟨(first x p).symm.trans (agreement u v link x),
    (second x p).symm.trans (second_constant v (TwoBases.gap f b link) x)⟩⟩

theorem TailStep.units (a : TailStep S m L) (r : Regular S) :
    ∃ N, ∃ c : Prop, ∀ x, N≤x → x%3≠0 ∨ x%2≠0 → (S x ↔ c) := by
  obtain ⟨c,h⟩ := a.link r
  refine ⟨6*(2^m*L)+2,c,fun x high ok => ?_⟩
  by_cases z : x%2≠0
  · have u := Nat.le_mul_of_pos_left L (Nat.two_pow_pos m)
    rw [a.odd (by omega) z,Nat.add_comm]
    exact (h _ (by omega)).1
  by_cases one : x%3=1
  · have e := (h (x/3) (by omega)).1
    rwa [show 1+3*(x/3)=x by omega] at e
  have e := (h (x/6) (by omega)).2
  rwa [show 2*(1+3*(x/6))=x by omega] at e

end Collatz.Basin
