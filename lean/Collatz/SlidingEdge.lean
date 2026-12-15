import Collatz.PairedRows

/-!
# Slide the cutoff across one bit length

Fix a component escaping from below $A=2^k$ and look
for a row in $[A,2A)$ in that component passing both
tests forever (`Multiplier.JointIn`). If there is none
we can place many reversals **inside that one bit length**.
There is no change in the component as we vary the cutoff.

For $40d+642\le k$, put $r=2^d$ and $S=A/(8r)$.
Take $m_j=A+jS$ for $j=0,\ldots,r-1$. The actual
cutoffs are $N_j=\lfloor3m_j/2\rfloor$. They are spaced
at least $S$ apart. Each reversal satisfies
$$
       A\le z_j<N_j\le v_j<2A,
       \qquad 32r(v_j-z_j)\le v_j .
$$
So $2(v_j-z_j)<S$. The two rows for one cutoff
lie strictly before the two for the next. We have
obtained $r$ disjoint intervals of **starting values**.
-/

namespace Collatz.Multiplier

open FirstRows LastSource

variable {x m z v k d L C r S : Nat}

def JointIn (x k : Nat) :=
  ∃ z, 2^k≤z ∧ z<2^(k+1) ∧ Meet T x z ∧ JointWinner z

def Reversals (x k r L : Nat) :=
  ∃ z v : Fin r → Nat,
    (∀ j, 2^k≤z j ∧ v j<2^(k+1) ∧ Reversal x (z j) (v j) L) ∧
    ∀ j l, j<l → v j<z l

def gridStart (k S j : Nat) := 2^k+j*S

theorem grid_width (b : 40*d+642≤k) : ∃ S, 8*2^d*S=2^k := by
  refine ⟨2^(k-(3+d)),?_⟩
  rw [show 8=2^3 from rfl,← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le (by omega)]

theorem grid_bounds (w : 8*2^d*S=2^k) (j : Fin (2^d)) :
    2^k≤gridStart k S j.val ∧ 8*gridStart k S j.val≤9*2^k := by
  have h := Nat.mul_le_mul_right S (Nat.le_of_lt j.isLt)
  rw [Nat.mul_assoc] at w
  unfold gridStart
  omega

theorem grid_short (w : 8*2^d*S=2^k) (p : v<2^(k+1))
    (g : 2^(d+5)*(v-z)≤v) : 2*(v-z)<S := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(d+5))
  rw [Nat.mul_left_comm (2^_) 2]
  have s : 2^(d+5)*S=4*2^k := by
    rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc]
    rw [Nat.mul_assoc] at w
    omega
  rw [s]
  rw [Nat.pow_succ] at p
  omega

theorem grid_order {z' v' : Nat} (j l : Fin r) (p : j<l)
    (a : z<edge (gridStart k S j)) (u : 2*(v-z)<S)
    (b : edge (gridStart k S l)≤v') (t : 2*(v'-z')<S) : v<z' := by
  have g := Nat.mul_le_mul_right S (show j.val+1≤l.val from p)
  rw [Nat.succ_mul] at g
  unfold edge gridStart at a b
  omega

set_option exponentiation.threshold 512

theorem grid_pair (b : 40*d+642≤k) (p : x<2^k) (e : Escapes T x)
    (g : GapThrough L C) (c : C<2^(d+5)) (f : ¬JointIn x k)
    (w : 8*2^d*S=2^k) (j : Fin (2^d)) :
    ∃ z v, (2^k≤z ∧ v<2^(k+1) ∧ Reversal x z v L) ∧
      z<edge (gridStart k S j) ∧ edge (gridStart k S j)≤v ∧ 2*(v-z)<S := by
  obtain ⟨u,h⟩ := grid_bounds w j
  have t := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 500≤k)) u
  obtain ⟨z,v,a⟩ := window_pair t (by unfold edge;omega) e
  have y := Nat.le_trans u a.lower
  have r : v<2^(k+1) := by
    have := a.interval.2
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos k
    omega
  rcases a.choice u b g c with m|⟨l,n,o⟩
  · exact (f ⟨z,y,Nat.lt_of_le_of_lt a.order r,a.meet,m⟩).elim
  exact ⟨z,v,⟨y,r,o⟩,l,n,grid_short w r (a.close u b)⟩

theorem joint_or_many (b : 40*d+642≤k) (p : x<2^k) (e : Escapes T x)
    (g : GapThrough L C) (c : C<2^(d+5)) :
    JointIn x k ∨ Reversals x k (2^d) L := by
  by_cases f : JointIn x k
  · exact Or.inl f
  obtain ⟨S,w⟩ := grid_width b
  have a := grid_pair b p e g c f w
  let z := fun j => Classical.choose (a j)
  have u := fun j => Classical.choose_spec (a j)
  let v := fun j => Classical.choose (u j)
  have t := fun j => Classical.choose_spec (u j)
  refine Or.inr ⟨z,v,fun j => (t j).1,fun j l h => ?_⟩
  exact grid_order j l h (t j).2.1 (t j).2.2.2 (t l).2.2.1 (t l).2.2.2

/-!
# A dichotomy at every sufficiently large bit length

The integer gap alone gives $L=d+4$. Hence with
$d=\lfloor(k-642)/40\rfloor$ and $k\ge642$, the
second alternative requires at least $2^d$ distinct
starts of **each** kind. Each larger member saves
at least $d+5$ steps. In particular the count grows
at least as a constant times the fortieth root of the
lower end of the band.

The alternatives in `Multiplier.joint_or_many` are
inclusive. A component could have a row winning both
contests and also have many pairs disagreeing. We
claim neither that an escaping component exists nor
that any pair of this kind is possible.
-/

theorem every_band (b : 40*d+642≤k) (p : x<2^k) (e : Escapes T x) :
    JointIn x k ∨ Reversals x k (2^d) (d+4) :=
  joint_or_many b p e (integer_gap (d+4)) (Nat.pow_lt_pow_right (by decide) (by omega))

end Collatz.Multiplier
