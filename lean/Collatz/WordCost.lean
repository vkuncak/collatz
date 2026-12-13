import Collatz.DigitCost
import Collatz.Coordinated

/-!
# The cost of a parity word

A parity word $w$ of length $t$ with $h$ rises has an integer correction
$C(w)$ (`Coordinated.correction`). The shifted affine formula is
$$
2^t(T^t(x)+1)=3^h(x+1)+C(w).
$$
The right side is divisible by $2^t$ exactly when the word is realized at $x$.
We can compute $C(w)$ before we know $x$. Each fall contributes one term
$2^a3^b$, where $a$ counts earlier steps and $b$ counts later rises.

Apply the previous search to $C(w)$ (`WordCost.price`). Suppose a $k$-bit
start realizes a long word of length $k+3n$ with $k\le4500n$. For a fixed term
allowance, the cost is then at least $(3-1/s)n$ for any fixed positive integer
$s$, once the word is sufficiently long. This uses the same Subspace Theorem
assumption (`CollatzAnalysis.linear_price`). There is **no bound on the number
of visits** in this argument.
-/

namespace Collatz.WordCost

open Coordinated DigitCost

/-- The least cost of splitting the shifted correction of a word into at most
$d+1$ terms. Zero costs nothing. -/
def price (d : Nat) (w : List Bool) := least d (correction w)

/-- Join two bounds on subwords. Both factors in the composition
formula are free in the cost. -/
theorem append (u v : List Bool) (d e : Nat) :
    price (d+e+1) (u++v) ≤ price d u + price e v := by
  unfold price
  rw [correction_append]
  have left := scale d (correction u) 0 (rises v)
  have right := scale e (correction v) u.length 0
  rw [Nat.pow_zero,Nat.one_mul] at left
  rw [Nat.pow_zero,Nat.mul_one] at right
  exact Nat.le_trans (combine _ _ _ _) (Nat.add_le_add left right)

theorem max_numerator (w : List Bool) : 3^rises w + correction w ≤ 3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [rises,correction,List.length_cons,Bool.toNat_false,
      Bool.toNat_true,Nat.zero_add,Nat.pow_succ] <;>
      try rw [Nat.add_comm 1,Nat.pow_succ]
    all_goals omega

theorem size {x k : Nat} (hi : x < 2^k) (w : List Bool) :
    x < numerator x w ∧ numerator x w ≤ 2^(k+2*w.length) := by
  have p := Nat.le_mul_of_pos_left (x+1) (Nat.pow_pos (show 0 < 3 by decide) (n:=rises w))
  have t := max_numerator w
  have h := Nat.le_mul_of_pos_right (correction w) (show 0 < x+1 by omega)
  rw [numerator,Nat.pow_add,Nat.pow_mul]
  refine ⟨by omega,?_⟩
  have c := Nat.mul_le_mul (show x+1 ≤ 2^k by omega)
    (Nat.le_trans t (Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) _))
  rw [Nat.mul_add,Nat.mul_comm (x+1),Nat.mul_comm (x+1)] at c
  omega

/-!
## A bound just from the positions of the falls

Trim the initial and final rises from any block with a fall. The
removed powers of two and three can be put back without cost.
Within the remaining part, a fall costs at most one bit and a rise
costs at most $\log_2 3$ before rounding the total up.
-/

theorem offset_bound (w : List Bool) :
    correction w + 3^rises w ≤ 2^(w.length-rises w)*3^rises w := by
  have cnt (v : List Bool) : rises v ≤ v.length := by
    induction v with
    | nil => exact Nat.le_refl _
    | cons b v ih =>
      cases b <;> simp [rises] <;> omega
  induction w with
  | nil => decide
  | cons b w ih =>
    have h := cnt w
    cases b with
    | false =>
      rw [correction,rises,List.length_cons,show false.toNat = 0 from rfl,Nat.zero_add,
        Nat.succ_sub h,Nat.pow_succ,Nat.mul_right_comm]
      omega
    | true =>
      rw [correction,rises,List.length_cons,show true.toNat = 1 from rfl,Nat.add_comm 1,
        Nat.add_sub_add_right,Nat.pow_succ,← Nat.mul_assoc]
      omega

theorem trim (a b : Nat) (w : List Bool) :
    correction (List.replicate a true ++ w ++ List.replicate b true) =
      2^a*3^b*correction w := by
  have all (n : Nat) : correction (List.replicate n true) = 0 ∧
      rises (List.replicate n true) = n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [List.replicate_succ,correction,rises,ih,Nat.add_comm]
  rw [correction_append,correction_append,(all a).1,(all b).1,(all b).2,
    List.length_replicate,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  ac_rfl

theorem block_price (a b : Nat) (w : List Bool) {k : Nat}
    (room : 3^rises w ≤ 2^k) :
    price 0 (List.replicate a true ++ w ++ List.replicate b true) ≤
      w.length-rises w+k := by
  have upper := Nat.le_trans (offset_bound w)
    (Nat.mul_le_mul_left (2^(w.length-rises w)) room)
  rw [← Nat.pow_add] at upper
  have p := Nat.pow_pos (show 0 < 3 by decide) (n:=rises w)
  rw [price,trim]
  exact Nat.le_trans (free_scale _ _ _ _) ((bits_iff _ _).mpr (by omega))

/-!
## Covering all falls by intervals

Give each block a free run of rises at each end. The middle
is one of the covering intervals. It can be empty. Only the
rises **inside** the intervals are counted by `WordCost.kept`.

We use $3^{200}<2^{317}$ so the upper bound is entirely in
integers. Rounding up costs at most $199/200$ per block.
-/

set_option exponentiation.threshold 317 in
theorem decimal (h : Nat) : 3^h ≤ 2^((317*h+199)/200) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 200 ≠ 0)).mp
  have le := Nat.pow_le_pow_left (show 3^200 ≤ 2^317 by decide) h
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm h 200]
  rw [← Nat.pow_mul,← Nat.pow_mul] at le
  exact Nat.le_trans le (Nat.pow_le_pow_right (by decide) (by omega))

/-- A middle word together with the number of rises to place before and after it. -/
structure Block where
  before : Nat
  middle : List Bool
  after : Nat

/-- Restore the leading and trailing rises around the middle word. -/
def Block.word (b : Block) :=
  List.replicate b.before true ++ b.middle ++ List.replicate b.after true

/-- Assemble the complete parity word by concatenating the expanded blocks. -/
def flatten (v : List Block) := (v.map Block.word).flatten

/-- Count only the rises inside the middle words of the blocks. -/
def kept (v : List Block) := (v.map (fun b => rises b.middle)).sum

theorem block_count (b : Block) :
    b.word.length - rises b.word = b.middle.length-rises b.middle ∧
    rises b.word ≤ b.word.length := by
  have ones (n : Nat) : rises (List.replicate n true) = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,rises,ih,Nat.add_comm]
  have cnt (v : List Bool) : rises v ≤ v.length := by
    induction v with
    | nil => exact Nat.le_refl _
    | cons b v ih =>
      cases b <;> simp [rises] <;> omega
  have := cnt b.middle
  simp only [Block.word,List.length_append,rises_append,List.length_replicate,ones]
  omega

theorem cover_price (v : List Block) :
    let w := flatten v
    rises w ≤ w.length ∧
    200*price v.length w ≤ 200*(w.length-rises w) + 317*kept v + 199*v.length := by
  induction v with
  | nil =>
    have h : price 0 []=0 := zero 0
    change 0 ≤ 0 ∧ 200*price 0 [] ≤ 0
    omega
  | cons b v ih =>
    dsimp only at ih ⊢
    have count := block_count b
    have q := append b.word (flatten v) 0 v.length
    rw [Nat.zero_add] at q
    have h : price 0 b.word ≤
        b.middle.length-rises b.middle+(317*rises b.middle+199)/200 :=
      block_price _ _ _ (decimal _)
    have eq : flatten (b::v)=b.word++flatten v := rfl
    rw [eq,rises_append,List.length_append,List.length_cons,
      show kept (b::v)=rises b.middle+kept v from rfl]
    omega

end Collatz.WordCost
