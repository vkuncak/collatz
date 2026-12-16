import Collatz.StreamBandTest
import Collatz.CoefficientSearch
import Collatz.PowerGap

/-!
# The same test decides actual descent

There is a second reason to care about rise counts. At a fixed
positive time $k$ and **any** start $x\ge 2^k$, the shortcut is
strictly below its starting value exactly when $3^h<2^k$.
Here $h$ is the number of odd inputs among the first $k$ steps. This statement needs
no assumption about earlier drops.

For one direction just omit the added ones. In the other
direction we need to control their effect. Put $f=k-h$.
The envelope from [Chapter 2](Chapter02.html) says
$$
  2^k(T^k(x)+1)\le 3^h(x+2^f).
$$
At $h\ge 2$ we use the
[separation of powers](results.html#r-power-distance)
(`PowerGap.Separation`). When $3^h<2^k$, we have
$3^h<2^h(2^k-3^h)$. Even the worst additive correction is
therefore too small to prevent descent. The two smaller counts
are elementary. The core proof takes the separation as a visible
premise. The separate Mathlib development supplies that premise.

This is a statement through the first $k$ bits. For longer times
the coefficient alone need not decide actual descent. For example
$T^8(7)=8$ with $3^5=243<256$. The eighth input is odd,
and there was already a drop at step seven.
-/

namespace Collatz.Bands

theorem correction (sep : PowerGap.Separation) {k h : Nat} (p : 3^h<2^k) :
    3^h<2^h*(2^k-3^h+1) := by
  match h with
  | 0 => simp only [Nat.pow_zero,Nat.one_mul] at *; omega
  | 1 => simp only [Nat.pow_one] at *; omega
  | h+2 =>
    have e := sep k (h+2) (by omega) p
    rw [Nat.mul_succ]
    exact Nat.lt_of_lt_of_le e (Nat.le_add_right _ _)

theorem descent (sep : PowerGap.Separation) {k x : Nat} (large : 2^k≤x) :
    walk k x<x ↔ 3^oddCount k x<2^k := by
  refine ⟨WordComparison.drops,fun p => ?_⟩
  have extra := Nat.mul_lt_mul_of_pos_left (correction sep p)
    (Nat.two_pow_pos (WordGrowth.falls k x))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm (WordGrowth.falls k x),
    WordGrowth.split_count,Nat.mul_succ] at extra
  have le := Nat.mul_le_mul_right (2^k-3^oddCount k x) large
  have eq := Nat.mul_sub x (2^k) (3^oddCount k x)
  have hi := WordGrowth.envelope k x
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ x,
    Nat.mul_comm _ (2^WordGrowth.falls k x)] at hi
  have out : 2^k*walk k x<2^k*x := by
    have ll := Nat.mul_le_mul_left x (Nat.le_of_lt p)
    rw [Nat.mul_comm (2^k) x]
    omega
  exact Nat.lt_of_mul_lt_mul_left out

theorem same_descent (sep : PowerGap.Separation) {k x y : Nat}
    (lx : 2^k≤x) (ly : 2^k≤y) (low : x%2^k=y%2^k) :
    walk k x<x ↔ walk k y<y := by
  rw [descent sep lx,descent sep ly,same_low low]

theorem band_descent (sep : PowerGap.Separation) {k x B : Nat}
    (large : 2^k≤x) (lo : 3^B<2^k) (hi : 2^k≤3^(B+1)) :
    walk k x<x ↔ walk k (2^k+x%2^k)<3^(B+1) := by
  rw [descent sep large,show walk k (2^k+x%2^k)<3^(B+1) ↔
    ¬3^(B+1)≤walk k (2^k+x%2^k) from Nat.not_le.symm, height (Nat.mod_lt x (Nat.two_pow_pos k)),reduce]
  constructor
  · intro s h
    have tmp := Nat.pow_le_pow_right (by decide : 0<3) h
    exact Nat.not_le_of_lt s (Nat.le_trans hi tmp)
  · intro s
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) lo

theorem after_drop : walk 7 7=5 ∧ walk 8 7=8 ∧ 3^oddCount 8 7<2^8 := by decide

end Collatz.Bands
