import Collatz.StreamSoloClock
import Collatz.StreamStride

/-!
# A consequence for maximum height

Take one of these words of length $n$, with $h$ rises.
Among the possible continuations choose $m$ consecutive
falls. The resulting word still wins. Its multiplier must
be at least one, so $3^h\ge2^{n+m}$. Thus **every**
representative $x$ of the prefix has $T^n(x)\ge2^m x$,
regardless of its actual continuation (`Obdd.charged`).
For $m=\lfloor n/D\rfloor$ this is an exponential factor
in the bit length.

We can use the same low addresses in an arithmetic
progression with odd stride. The [permutation of low
bits](Chapter77.html) gives a position in any consecutive
$2^n$ terms, even when the stride itself depends on $n$.
-/

namespace Collatz.Obdd

open WordGrowth ResidueProduct Multiplier DropScan Coordinated

variable {u : Word} {m x r n a c : Nat}

theorem no_ones (m : Nat) : ones (List.replicate m false)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,ones] at ih ⊢;exact ih

theorem charged (p : WinsAll m u) (e : matchesWord x u) : 2^m*x≤walk u.length x := by
  have b := (p.2 (List.replicate m false) (List.length_replicate ..)).bound
  rw [List.length_append,List.length_replicate,ones_append,no_ones,Nat.add_zero,Nat.pow_add] at b
  have f := prefix_count e (Nat.le_refl _)
  rw [List.take_length] at f
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos u.length)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right x b) (by rw [← f];exact TwoSided.backward ..)

def position (n a c r : Nat) := binaryRoot a (c+(2^n-r)) n

theorem bit_lift (odd : a%2=1) (size : 2^n≤c) (small : r<2^n) :
    position n a c r<2^n ∧ ∃ A, 0<A ∧ a*position n a c r+c=r+2^n*A := by
  have h : position n a c r<2^n := binaryRoot_lt ..
  have b := (OrderWalk.root odd h small c).mp rfl
  have p := Nat.mod_add_div (a*position n a c r+c) (2^n)
  rw [b] at p
  exact ⟨h,_,Nat.div_pos (by omega) (Nat.two_pow_pos _),p.symm⟩

theorem position_inj {s : Nat} (odd : a%2=1) (small : r<2^n) (other : s<2^n)
    (h : position n a c r=position n a c s) : r=s := by
  have b : position n a c s<2^n := binaryRoot_lt ..
  exact ((OrderWalk.root odd b small c).mp h).symm.trans ((OrderWalk.root odd b other c).mp rfl)

end Collatz.Obdd
