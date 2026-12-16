import Collatz.StreamNewDigit

/-!
# A two-branch generator for the allowed dates

No logarithms or rounding are needed. Start at $(i,j)=(1,1)$.
For the next fall, add $(2,1)$ if the new multiplier still
exceeds one. Otherwise add $(3,2)$. In terms of the multiplier
$G=3^j/2^i$ this is
$$
      G\longmapsto
      \begin{cases}3G/4&3G>4,\\9G/8&3G\le4.\end{cases}
$$
Here $1<G\le3/2$. This elementary rotation in logarithms
describes the possible changes of a **test**. It is not
a dynamical model of the Collatz orbit itself.
-/

namespace Collatz.Credit

variable {i j k : Nat}

def slot : Nat → Nat × Nat
  | 0 => (1,1)
  | k+1 =>
    let i := (slot k).1
    let j := (slot k).2
    if 4*2^i<3*3^j then (i+2,j+1) else (i+3,j+2)

theorem window (i j : Nat) : Calendar i j ↔ 3^j≤2^i+2^(i-1) ∧ 2^i<3^j := by
  cases i with
  | zero =>
    constructor
    · intro a
      have := a.time
      omega
    rintro ⟨a,b⟩
    cases j with
    | zero => omega
    | succ j =>
      have := Nat.pow_pos (n:=j) (by decide : 0<3)
      rw [Nat.pow_succ] at a
      omega
  | succ i =>
    cases j with
    | zero =>
      have := Nat.two_pow_pos i
      rw [Calendar,Nat.pow_succ]
      omega
    | succ j =>
      simp only [Calendar,Nat.add_sub_cancel,Nat.pow_succ]
      omega

theorem slot_ok (k : Nat) :
    Calendar (slot k).1 (slot k).2 ∧ (slot k).1=k+(slot k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h,l⟩ := ih
    have p := h.time
    have g := (window ..).mp h
    have h' : 2^((slot k).1-1)*2=2^(slot k).1 := by
      rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel p]
    rw [slot]
    dsimp only
    split
    · simp only [Calendar,Nat.add_sub_cancel,Nat.pow_succ]
      omega
    simp only [Calendar,show (slot k).2+2-1=(slot k).2+1 by omega,Nat.pow_succ]
    omega

theorem Calendar.le_time (p : Calendar i j) : j≤i := by
  have h := Nat.pow_le_pow_left (show 2≤3 by decide) (j-1)
  have l := Nat.le_trans (Nat.mul_le_mul_left 2 h) p.2.1
  rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel p.1] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp l

theorem crossing (p : Calendar (k+i) i) (q : Calendar (k+j) j) : j≤i := by
  apply Nat.le_of_not_gt
  intro b
  obtain ⟨e,h⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  have g := Nat.mul_lt_mul_of_pos_right p.2.2 (Nat.two_pow_pos e)
  have f := Nat.pow_le_pow_left (show 2≤3 by decide) e
  have z := Nat.lt_of_lt_of_le g (Nat.mul_le_mul_left _ f)
  rw [← Nat.pow_add,← Nat.pow_add,show i+e=j-1 by omega,
    show k+i+e=k+j-1 by omega] at z
  have m := q.2.1
  rw [show k+j=k+j-1+1 by omega,Nat.pow_succ] at m
  omega

theorem Calendar.is_slot (p : Calendar i j) : slot (i-j)=(i,j) := by
  let k := i-j
  obtain ⟨q,e⟩ := slot_ok k
  have h : k+j=i := Nat.sub_add_cancel p.le_time
  have m : Calendar (k+j) j := h.symm ▸ p
  rw [e] at q
  have u := Nat.le_antisymm (crossing m q) (crossing q m)
  exact Prod.ext (by change (slot k).1=i;omega) u

end Collatz.Credit
