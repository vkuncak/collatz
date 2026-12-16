import Collatz.StreamTritCredit

/-!
# Enough room between two increments

A winning rival has a smaller increment than the original
start, unless they tie. To use a comparison between increments
for **actual** starts we need a margin. We prove
$$
     2^d3^r>2^s3^j
     \quad\Longrightarrow\quad
     d<3(2^d3^r-2^s3^j).
$$
Cancel common twos and threes. For $3^w<2^l$ we need
$l<3(2^l-3^w)$. If $l>2w$, the gap is already at least
$2^{l-1}$. Otherwise the [separation of powers](results.html#r-power-distance)
gives a gap larger than $(3/2)^w\ge w$ for $w\ge2$.
The two smaller exponents are immediate. We keep the
separation hypothesis explicit in core Lean. The Mathlib
development proves it without additional assumptions.
-/

namespace Collatz.Credit

variable {s d j r l w : Nat}

theorem growth (w : Nat) : w*2^w≤3^w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rcases Nat.lt_or_ge w 2 with p|p
    · rcases (show w=0 ∨ w=1 by omega) with rfl|rfl <;> decide
    rw [Nat.pow_succ,Nat.pow_succ]
    have := Nat.mul_le_mul_right (2^w) (show (w+1)*2≤w*3 by omega)
    rw [Nat.mul_right_comm,Nat.mul_right_comm w 3] at this
    rw [← Nat.mul_assoc]
    omega

theorem slack (gap : PowerGap.Separation) (a : 3^w<2^l) :
    l<3*(2^l-3^w) := by
  rcases Nat.lt_or_ge (2*w) l with p|p
  · have b : 2*3^w≤2^l := by
      calc
        _ ≤ 2*4^w := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) w)
        _ = 2^(2*w+1) := by rw [Nat.pow_succ',Nat.pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) p
    have := Nat.lt_two_pow_self (n:=l)
    omega
  by_cases b : w<2
  · omega
  have q := Nat.le_trans (growth w) (Nat.le_of_lt (gap l w (by omega) a))
  rw [Nat.mul_comm w] at q
  have z := Nat.le_of_mul_le_mul_left q (Nat.two_pow_pos _)
  omega

theorem one_side (gap : PowerGap.Separation) (a : 3^j<2^d*3^r) :
    d<3*(2^d*3^r-3^j) := by
  by_cases b : d=0
  · omega
  rcases Nat.le_total j r with p|p
  · have u : 3^j≤3^r := Nat.pow_le_pow_right (by decide) p
    have z := Nat.lt_two_pow_self (n:=d)
    have k : d≤(2^d-1)*3^r := Nat.le_trans (by omega)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    rw [Nat.sub_mul,Nat.one_mul] at k
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.pow_add,Nat.mul_comm (2^d)] at a ⊢
  have l := slack gap (Nat.lt_of_mul_lt_mul_left a)
  rw [← Nat.mul_sub]
  have := Nat.le_mul_of_pos_left (2^d-3^i) (Nat.pow_pos (n:=r) (by decide : 0<3))
  omega

theorem margin (gap : PowerGap.Separation) (a : 2^s*3^j<2^d*3^r) :
    d<3*(2^d*3^r-2^s*3^j) := by
  induction d generalizing s with
  | zero => omega
  | succ d ih =>
    cases s with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at a ⊢
      exact one_side gap a
    | succ s =>
      simp only [Nat.pow_succ',Nat.mul_assoc] at a ⊢
      have := ih (Nat.lt_of_mul_lt_mul_left a)
      omega

end Collatz.Credit
