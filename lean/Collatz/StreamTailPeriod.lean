import Collatz.StreamAffineTest

/-!
# Filling in the beginning of the periodic sequence

Small inputs may spoil exact identities. Replace $S(x)$ by
$D(x)=S(2^{Lm}x)$ (`Basin.shiftUp`). This leaves all answers
unchanged at $x\ge L$ because all the extra steps are
halvings. Now $D(4^m x)=D(x)$ even for small inputs, since
a positive $x$ has been moved high enough first.

The sequence $G(x)=D(3x+1)$ still has a period on a tail.
As in [Chapter 82](Chapter82.html), multiplication by $4^m$
makes that period valid everywhere. The rule $G(6x+1)=G(2x)$
holds at all large $x$ by the common successor of $6x+1$
and $3(6x+1)+1$. Use the period to bring the rule back to
every $x$. Again $G$ has a period prime to six.
-/

namespace Collatz.Basin

open TwoBases

def shiftUp (S : Question) (m L : Nat) : Question := fun x => S (2^(L*m)*x)

variable {S : Question} {m L : Nat}

theorem TailStep.shift (a : TailStep S m L) : AgreeFrom (shiftUp S m L) S L := by
  intro x l
  have e := a.repeat L _ (Nat.mul_le_mul_left (2^(L*m)) l)
  rw [(InverseTime.skip_halves ..).1] at e
  exact e.symm

theorem TailStep.four (a : TailStep S m L) (x : Nat) :
    shiftUp S m L (2^(2*m)*x) ↔ shiftUp S m L x := by
  by_cases c : x=0
  · simp [c]
  have v : L≤2^(L*m)*x :=
    Nat.le_trans (Nat.le_mul_of_pos_right L a.positive) (Nat.le_trans
      (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ (by omega)))
  have e := a.repeat 2 _ (Nat.mul_le_mul_left (2^(2*m)) v)
  rw [(InverseTime.skip_halves ..).1] at e
  rw [shiftUp,Nat.mul_left_comm]
  exact e.symm

theorem TailStep.expand (a : TailStep S m L) : Expand (third (shiftUp S m L)) := by
  obtain ⟨b,e⟩ := power_form m
  have p := a.positive
  have k : 2^(2*m)=2*2^(2*m-1) := by
    rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have big := Nat.two_pow_pos (2*m-1)
  refine ⟨_,b,big,by omega,fun x => ?_⟩
  have eq : 1+3*(2*2^(2*m-1)*x+b)=2^(2*m)*(1+3*x) := by
    rw [← k,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3]
    omega
  unfold third sectionAt
  rw [eq]
  exact a.four _

theorem TailStep.good (a : TailStep S m L) (r : Regular S) :
    GoodPeriod (third (shiftUp S m L)) := by
  let g := third (shiftUp S m L)
  have same : AgreeFrom g (third S) L := fun _ h => a.shift _ (by omega)
  obtain ⟨p,N,u,e⟩ := a.periodic r
  have z : Eventual g := by
    refine ⟨p,N+L,u,fun x l => ?_⟩
    rw [same _ (by omega),same x (by omega),e _ (by omega)]
  obtain ⟨q,h,k⟩ := a.expand.promote z
  have late (x : Nat) (v : L≤x) : g (6*x+1) ↔ g (2*x) := by
    rw [same _ (by omega),same _ (by omega)]
    change S (1+3*(6*x+1)) ↔ S (1+3*(2*x))
    rw [show 1+3*(6*x+1)=3*(1+3*(2*x))+1 by omega]
    exact (a.odd (by omega) (by omega)).symm
  refine a.expand.reduce ?_ h k
  intro x
  have pos := Nat.le_mul_of_pos_right L h
  have eq := late (x+L*q) (by omega)
  change Period g q at k
  rw [show 6*(x+L*q)+1=6*x+1+6*L*q by rw [Nat.mul_assoc];omega,
      show 2*(x+L*q)=2*x+2*L*q by rw [Nat.mul_assoc];omega,k.many,k.many] at eq
  exact eq

end Collatz.Basin
