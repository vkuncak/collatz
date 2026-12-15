import Collatz.GapOdd

/-!
# Three fractions hidden in the rows

At gap six, $K=64L$. With seven future steps
in the band, the initial row must be in one of
three pairs (`Gap.centers_ok`, checked in the
kernel). Each pair puts $(y+1)/K$ close to a
particular fraction.

| Rows | Fraction |
|---|---:|
| 214, 215 | $8/19$ |
| 322, 323 | $12/19$ |
| 484, 485 | $18/19$ |

These fractions cycle under multiplication by
$3/2$ followed by reduction modulo one. The last
one gives $27/19=1+8/19$. For the corresponding
numerator $c$ measure the error in integers
(`Gap.error`)
$$
             E=|19(y+1)-cK|.
$$
The row bounds give $E\le4L$. Also $E>0$ since
19 divides neither $c$ nor the power of two $K$
(`Gap.nonzero`).
-/

namespace Collatz.Gap

open Digit Wrap

def phase (y : Nat) := if y<256 then 8 else if y<400 then 12 else 18

def cluster (y : Nat) : Bool := (214≤y && y≤215) ||
  (322≤y && y≤323) || (484≤y && y≤485)

def centers : Bool :=
  (List.range 512).all fun y => !live 6 7 y || cluster y

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
theorem centers_ok : centers=true := by decide +kernel

def error (a x : Nat) :=
  let y := 19*(x+1)
  let z := phase (row a x)*(512*2^a)
  (y-z)+(z-y)

variable {a n x : Nat}

theorem cluster_spec (h : Stays a 6 7 x) :
    (214*2^a≤x ∧ x<216*2^a ∧ phase (row a x)=8) ∨
    (322*2^a≤x ∧ x<324*2^a ∧ phase (row a x)=12) ∨
    (484*2^a≤x ∧ x<486*2^a ∧ phase (row a x)=18) := by
  have r := path h
  have e : row a x<512 := (active_iff.mp (View.valid_of r)).2.1
  have c := List.all_eq_true.mp centers_ok _ (List.mem_range.mpr e)
  simp [r,cluster] at c
  have p := Nat.two_pow_pos a
  rw [← Nat.le_div_iff_mul_le p,← Nat.div_lt_iff_lt_mul p,← Nat.le_div_iff_mul_le p,
      ← Nat.div_lt_iff_lt_mul p,← Nat.le_div_iff_mul_le p,← Nat.div_lt_iff_lt_mul p]
  unfold phase row at *
  split
  · omega
  split <;> omega

theorem small_dist (h : Stays a 6 7 x) : error a x≤32*2^a := by
  have e := cluster_spec h
  unfold error
  dsimp only
  rcases e with ⟨_,_,v⟩|⟨_,_,v⟩|⟨_,_,v⟩ <;> rw [v] <;> omega

theorem nonzero (a x : Nat) : 0<error a x := by
  apply Nat.lt_of_not_ge
  intro n
  have h : 19*(x+1)=phase (row a x)*(512*2^a) := by
    unfold error at n
    dsimp only at n
    omega
  have c : Nat.Coprime 19 (512*2^a) :=
    Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right a (by decide))
  have d : 19 ∣ phase (row a x) :=
    c.dvd_of_dvd_mul_right ⟨x+1,h.symm⟩
  unfold phase at d
  split at d
  · exact (by decide : ¬19∣8) d
  split at d
  · exact (by decide : ¬19∣12) d
  exact (by decide : ¬19∣18) d

end Collatz.Gap
