import Collatz.BandRecord
import Collatz.BinaryWords

/-!
# A ceiling that knows how many times we rose

Pair a positive $k$-bit start $x$ with the distance $j=2^k-x$
to the upper edge. Alongside the usual shortcut, apply the
shortcut with a **minus** sign to $j$ (`BandRecord.minus`).
This is the rule for the absolute values of the negative orbits.
The first $k$ parity decisions agree. When both inputs are odd,
the added and subtracted ones cancel in the sum.

For $i\le k$ let $h_i$ count the rises of $x$ and let $j_i$
be the companion value. Then
$$
   T^i x+j_i=2^{k-i}3^{h_i}.
$$
For example, $x=27$ pairs with 5. The two lists through step 5
are $27,41,62,31,47,71$ and $5,7,10,5,7,10$. At the last step
$71+10=3^4$. After $k$ steps the sum is odd, so the next
parity choices necessarily disagree. The earlier use of the
negative cycle through $-5$ (`Spread.triple_block`) is one
instance of cancellation.
-/

namespace Collatz.BandRecord

open WordGrowth

/-- Shortcut on magnitudes on the negative side of the integers. -/
def minus (j : Nat) := if j % 2 = 0 then j/2 else (3*j-1)/2

theorem minus_pos {j : Nat} (p : 0 < j) (i : Nat) : 0 < orbit minus i j := by
  induction i generalizing j with
  | zero => exact p
  | succ i ih => exact ih (by unfold minus; split <;> omega)

theorem pair_sum {x j m i : Nat} (h : x+j = 2^i*m) :
    walk i x + orbit minus i j = 3^oddCount i x*m := by
  induction i generalizing x j m with
  | zero => simpa [walk,orbit,oddCount] using h
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    rw [oddCount,Nat.pow_add,Nat.mul_comm (3^_),Nat.mul_assoc]
    apply ih
    have eq : T x + minus j = 3^(x%2)*(2^i*m) := by
      by_cases e : x%2 = 0
      · rw [T,minus,e,Nat.pow_zero]; split <;> split <;> omega
      · rw [T,minus,show x%2=1 by omega,Nat.pow_one]; split <;> split <;> omega
    rw [eq,Nat.mul_left_comm]

theorem companion {x j k i : Nat} (h : x+j = 2^k) (le : i ≤ k) :
    walk i x + orbit minus i j = 3^oddCount i x*2^(k-i) :=
  pair_sum (by rw [← Nat.pow_add,Nat.add_sub_of_le le,h])

theorem prefix_ceiling {x k i : Nat} (lt : x < 2^k) (le : i ≤ k) :
    walk i x + 1 ≤ 3^oddCount i x*2^(k-i) := by
  have e := companion (j:=2^k-x) (by omega) le (x:=x)
  have p := minus_pos (show 0<2^k-x by omega) i
  omega

theorem ceiling_scaled {x k i : Nat} (lt : x < 2^k) (le : i ≤ k) :
    2^i*(walk i x+1) ≤ 3^oddCount i x*2^k := by
  have h := Nat.mul_le_mul_left (2^i) (prefix_ceiling lt le)
  rwa [Nat.mul_left_comm,← Nat.pow_add,Nat.add_sub_of_le le] at h

theorem parity_pair {x j k i : Nat} (h : x+j = 2^k) (lt : i < k) :
    walk i x%2 = orbit minus i j%2 := by
  have e := companion h (Nat.le_of_lt lt)
  rw [show k-i = k-i-1+1 by omega,Nat.pow_succ,← Nat.mul_assoc] at e
  omega

theorem parity_split {x j k : Nat} (h : x+j = 2^k) :
    walk k x%2 ≠ orbit minus k j%2 := by
  have e := companion h (Nat.le_refl _)
  rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at e
  have a : 3^oddCount k x%2 = 1 := by
    rw [Nat.pow_mod,show 3%2 = 1 from rfl,Nat.one_pow]
  omega

/-!
## Comparing two starts at the same early time

In the band $[2^{k-1},2^k)$, one extra rise more than covers
the difference in starting sizes. With equal counts we can read
the order **backwards** from the two companions (`BandRecord.order_iff`).
In particular, a tie means the companions have coalesced too.
-/

theorem by_count {k x y i : Nat} (sx : bits k x) (sy : bits k y)
    (le : i ≤ k) (lt : oddCount i x < oddCount i y) :
    walk i x < walk i y := by
  have hk : 0 < k := by
    by_cases z : k=0
    · subst k; simp [bits] at sx; omega
    omega
  have pw : 2^k = 2^(k-1)*2 := by
    rw [← Nat.pow_succ,show (k-1).succ=k by omega]
  have u := ceiling_scaled sx.2 le
  rw [pw,← Nat.mul_assoc,Nat.mul_right_comm] at u
  have l := Nat.le_trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0<3) (show oddCount i x+1 ≤ oddCount i y from lt))
    sy.1) (TwoSided.backward i y)
  rw [Nat.pow_succ] at l
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  have a : 3^oddCount i x*2*2^(k-1) ≤ 3^oddCount i x*3*2^(k-1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.two_pow_pos i))
    (Nat.le_trans u (Nat.le_trans a l))

theorem order_iff {k x y i : Nat} (sx : bits k x) (sy : bits k y) (le : i ≤ k) :
    walk i x < walk i y ↔
    oddCount i x < oddCount i y ∨
    (oddCount i x = oddCount i y ∧ orbit minus i (2^k-y) < orbit minus i (2^k-x)) := by
  rcases Nat.lt_trichotomy (oddCount i x) (oddCount i y) with l|e|g
  · exact iff_of_true (by_count sx sy le l) (.inl l)
  · have a := companion (Nat.add_sub_of_le (Nat.le_of_lt sx.2)) le
    have b := companion (Nat.add_sub_of_le (Nat.le_of_lt sy.2)) le
    rw [e] at a
    omega
  have := by_count sy sx le g
  omega

end Collatz.BandRecord
