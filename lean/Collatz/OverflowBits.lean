import Collatz.OverflowSign
import Collatz.WordShape

/-!
# The bitwise OR of a whole trajectory prefix

Write the successive binary expansions one under another.
Take their bitwise OR through time $n$ (`Overflow.joined`).
This sets a column if **any** of the values shows a one
there. Let $H$ be the largest of these values
(`WordShape.height`).

If $x<2^b$ and the orbit reaches that threshold, it sets
bit $b$ on the first crossing (`Overflow.crossed`).
Indeed $T$ cannot more than double its input.
For $x\ge2^b$ the deadline from the preceding section
always gives a visit by step $x$ (`Overflow.appears`).
To see this when $x>2^{b+1}$, put $k=x-2^{b+1}$
and use $x<2^{b+1+k}$. At equality one halving suffices.
Below that boundary the bit is already set.

For $n\ge x>0$, the OR therefore has a one in every
column $b$ covered by the sign test with $2^b\le H$.
Above $H$ it has none. If the test holds for all
$b\ge p$, dropping the bottom $p$ bits gives exactly
the corresponding part of
$$
                  2^{1+\lfloor\log_2 H\rfloor}-1
$$
(`Overflow.solid`). For $p=62$ the proof uses the
compiled height check through $2^{32}$. With a second
short computation [Chapter 55](Chapter55.html) reaches
$p=0$. The formula then describes every bit of the OR.
-/

namespace Collatz.Overflow

open WordShape

def joined (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => joined x t ||| walk (t+1) x

theorem column_spec (x n b : Nat) :
    (joined x n).testBit b = true ↔ ∃ i ≤ n, Digit.bit b (walk i x) = 1 := by
  have digit (y : Nat) : y.testBit b = true ↔ Digit.bit b y = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_iff]
    rfl
  induction n with
  | zero => simpa [walk,orbit,joined] using digit x
  | succ n ih =>
    simp only [joined,Nat.testBit_or,Bool.or_eq_true,ih,digit]
    constructor
    · rintro (⟨i,l,v⟩|h)
      · exact ⟨i,by omega,v⟩
      exact ⟨_,Nat.le_refl _,h⟩
    rintro ⟨i,l,h⟩
    by_cases e : i=n+1
    · exact .inr (e ▸ h)
    exact .inl ⟨i,by omega,h⟩

theorem top_bit {b x : Nat} (lo : 2^b ≤ x) (hi : x < 2^(b+1)) :
    Digit.bit b x = 1 := by
  rw [Nat.pow_succ] at hi
  have p := Nat.two_pow_pos b
  have l := (Nat.le_div_iff_mul_le p).mpr (show 1*2^b ≤ x by omega)
  have r := (Nat.div_lt_iff_lt_mul p).mpr (show x < 2*2^b by omega)
  unfold Digit.bit
  omega

theorem appears {b x : Nat} (small : SmallError b) (high : 2^b ≤ x) :
    ∃ t ≤ x, Digit.bit b (walk t x) = 1 := by
  by_cases l : x < 2^(b+1)
  · exact ⟨0,Nat.zero_le _,top_bit high l⟩
  by_cases e : x = 2^(b+1)
  · subst x
    exact ⟨1,Nat.two_pow_pos _,(Digit.delay b 1).2.2.1⟩
  let k := x-2^(b+1)
  have p : 0 < k := by unfold k;omega
  have d : x < 2^(b+1+k) := by
    have a := Nat.mul_le_mul_left (2^(b+1)) (Nat.lt_two_pow_self (n:=k))
    rw [Nat.mul_succ] at a
    have q : 2*k ≤ 2^(b+1)*k := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1≤b+1))
    rw [Nat.pow_add]
    unfold k at *
    omega
  obtain ⟨i,u,v⟩ := column small high d
  exact ⟨i,by unfold k at u;omega,v⟩

theorem crossed {b x t : Nat} (lo : x < 2^b) (hit : 2^b ≤ walk t x) :
    ∃ i ≤ t, Digit.bit b (walk i x) = 1 := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_of_ge hit lo)
  | succ t ih =>
    by_cases e : 2^b ≤ walk t x
    · obtain ⟨i,l,v⟩ := ih e
      exact ⟨i,by omega,v⟩
    refine ⟨_,Nat.le_refl _,top_bit hit ?_⟩
    rw [walk,orbit_succ,Nat.pow_succ]
    change T (walk t x) < _
    unfold T
    split <;> omega

theorem bit_iff {b x n : Nat} (small : SmallError b) (long : x ≤ n) :
    (joined x n).testBit b = true ↔ 2^b ≤ height x n := by
  rw [column_spec]
  constructor
  · rintro ⟨i,l,h⟩
    refine Nat.le_trans ?_ ((peak_spec x n).2.1 i l)
    apply Nat.le_of_not_lt
    intro a
    rw [Digit.bit,Nat.div_eq_of_lt a] at h
    contradiction
  intro a
  by_cases e : x < 2^b
  · obtain ⟨i,l,v⟩ := crossed (t:=peakTime x n) e a
    exact ⟨i,Nat.le_trans l (peak_spec x n).1,v⟩
  obtain ⟨i,l,v⟩ := appears small (Nat.le_of_not_lt e)
  exact ⟨i,Nat.le_trans l long,v⟩

theorem solid {x n p : Nat} (all : ∀ b ≥ p, SmallError b) (pos : 0 < x)
    (long : x ≤ n) :
    joined x n >>> p = (2^((height x n).log2+1)-1) >>> p := by
  have u : 0 < height x n := Nat.lt_of_lt_of_le pos ((peak_spec x n).2.1 0 (by omega))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [bit_iff (all _ (by omega)) long,decide_eq_true_iff, Nat.lt_succ_iff,
    Nat.le_log2 (Nat.ne_of_gt u)]

end Collatz.Overflow
