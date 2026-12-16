import Collatz.StreamFixedSteps

/-!
# Removing the factors two and three again

Cobham gives a period on a tail of $g$. Multiplying $3x+1$
by $4^m$ adds two whole blocks of initial halvings, so
$$
     g(4^m x+b)=g(x),\qquad 3b+1=4^m.
$$
In particular the slope is even. This moves the tail period
back to the beginning and lets us divide even periods by two.
For an odd period each residue has an even representative.
At an even index $x$, the start $3x+1$ is odd, so
$g(3x+1)=g(x)$. The identity extends to all indices by
periodicity. Now we can remove factors of three.

At this point we can no longer simply commute $3x+1$ with
$4x+1$. A block of $m$ steps only gave us the larger slope
$4^m$. We will use a second sequence instead.
-/

namespace Collatz.TwoBases

open Basin

def Expand (g : Question) :=
  ∃ u b, 0<u ∧ 0<b ∧ ∀ x, g (2*u*x+b) ↔ g x

def GoodPeriod (g : Question) :=
  ∃ p, 0<p ∧ Period g p ∧ p%2≠0 ∧ p%3≠0 ∧ Fixed g 3

variable {g S : Question} {m p : Nat}

theorem power_form (j : Nat) : ∃ b, 2^(2*j)=1+3*b := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨b,e⟩ := ih
    exact ⟨1+4*b,by rw [Nat.mul_succ,Nat.pow_add,e];omega⟩

theorem expand (a : Stride S m) : Expand (third S) := by
  obtain ⟨b,e⟩ := power_form m
  have p := a.positive
  have k : 2^(2*m)=2*2^(2*m-1) := by rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have big := Nat.two_pow_pos (2*m-1)
  refine ⟨_,b,big,by omega,fun x => ?_⟩
  have eq : 1+3*(2*2^(2*m-1)*x+b)=2^(2*m)*(1+3*x) := by
    rw [← k,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3]
    omega
  change S (1+3*(2*2^(2*m-1)*x+b)) ↔ S (1+3*x)
  rw [eq,← a.repeat 2 (2^(2*m)*(1+3*x)),(InverseTime.skip_halves ..).1]

theorem Expand.promote (a : Expand g) (e : Eventual g) : ∃ p, 0<p ∧ Period g p := by
  obtain ⟨u,b,z,l,h⟩ := a
  obtain ⟨p,N,t,per⟩ := e
  refine ⟨p,t,?_⟩
  induction N with
  | zero => exact fun x => per _ (Nat.zero_le _)
  | succ N ih =>
    apply ih
    intro x v
    have bnd : x≤2*u*x := Nat.le_mul_of_pos_left _ (by omega)
    have run (k : Nat) : g (2*u*x+b+k*p) ↔ g (2*u*x+b) := by
      induction k with
      | zero => simp
      | succ k a => rw [Nat.succ_mul k,← Nat.add_assoc,per _ (by omega),a]
    rw [← h (x+p),← h x,Nat.mul_add,Nat.add_right_comm _ _ b,run]

theorem Expand.reduce (a : Expand g) (rule : EvenRule g) (z : 0<p) (e : Period g p) :
    GoodPeriod g := by
  obtain ⟨u,b,_,_,h⟩ := a
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases t : p%2=0
    · apply ih (p/2) (by omega) (by omega)
      intro x
      rw [← h (x+p/2),← h x,Nat.mul_add,Nat.mul_comm 2 u,Nat.mul_assoc u 2 (p/2),
        show 2*(p/2)=p by omega,Nat.add_right_comm _ _ b,e.many]
    have three := e.three t rule
    by_cases v : p%3=0
    · apply ih (p/3) (by omega) (by omega)
      intro x
      rw [← three (x+p/3),← three x,show 3*(x+p/3)+1=3*x+1+p by omega,e _]
    exact ⟨p,z,e,t,v,three⟩

theorem good (a : Stride S m) (r : Regular S) : GoodPeriod (third S) := by
  obtain ⟨fs,k⟩ := criterion.mp r
  obtain ⟨_,z,e⟩ := (expand a).promote (tail (a.both k).1 (a.both k).2)
  refine (expand a).reduce ?_ z e
  intro x
  change S (1+3*(6*x+1)) ↔ S (1+3*(2*x))
  rw [show 1+3*(6*x+1)=3*(1+3*(2*x))+1 by omega]
  exact (a.odd (by omega)).symm

end Collatz.TwoBases
