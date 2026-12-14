import Collatz.QuietRows

/-!
# Why a disagreement costs two fifths

We compare neighboring heights by multiplying them. In the
column at time $t$, put $Y_x=T^t(x)$ (`walk`) and compare
$$
 \sum_{0\le x<2^t}Y_xY_{x+d}
 \quad\text{and}\quad
 \sum_{0\le x<2^t}Y_x^2.
$$
In the first sum use the actual start $x+d$ even when it lies
outside the starting interval. We count rows, including
repetitions. We use only column $t$.

An input with $h$ rises in its word has an output typically
on the scale of $3^h$ in this table. Start with that factor
(`Neighbors.scale`) and leave the fraction on the unit interval
for later. For a pair with $h,h'$ rises three weights matter.

* If the pair has already had a balanced meeting, keep
  $9^h$. Otherwise keep zero (`Neighbors.banked`).
* The product of the two factors is $3^{h+h'}$
  (`Neighbors.product`).
* A meeting with equal counts must fit inside the smaller of
  the two weights $9^h,9^{h'}$ (`Neighbors.overlap`).

We divide totals by $10^t$. The sum of the weights $9^h$
on the full set of starts is $10^t$ by `Modification.binary_weight_sum`.
-/

namespace Collatz.Neighbors

open Modification

def scale (t x : Nat) := 3 ^ oddCount t x

def square (t x : Nat) := 9 ^ oddCount t x

def product (d t x : Nat) := scale t x * scale t (x+d)

def banked (d t x : Nat) := if Met d t x then square t x else 0

def overlap (d t x : Nat) := min (square t x) (square t (x+d))

def tally (t : Nat) (f : Nat → Nat) := ((List.range (2^t)).map f).sum

theorem square_scale (t x : Nat) : square t x = scale t x * scale t x := by
  rw [square,scale,← Nat.mul_pow]

theorem banked_le (d t x : Nat) :
    banked d t x ≤ overlap d t x ∧ overlap d t x ≤ product d t x := by
  constructor
  · unfold banked
    split
    · rename_i h
      simp [overlap,square,h.2]
    exact Nat.zero_le _
  rw [overlap,square_scale,square_scale,product]
  rcases Nat.le_total (scale t x) (scale t (x+d)) with h|h
  · exact Nat.le_trans (Nat.min_le_left ..) (Nat.mul_le_mul_left _ h)
  exact Nat.le_trans (Nat.min_le_right ..) (Nat.mul_le_mul_right _ h)

theorem square_step (n x : Nat) :
    square (n+1) x + square (n+1) (x+2^n) = 10*square n x := by
  obtain ⟨e,f⟩ := binary_lifts n x
  have h : walk n x%2=0 ∨ walk n x%2=1 := by omega
  unfold square
  rcases h with a|a <;> rw [e,f,a] <;>
    simp only [Nat.add_zero,Nat.sub_zero,Nat.sub_self,Nat.pow_succ] <;> omega

/-!
## The two lifts of a pair

Add $2^t$ to both starts. Each input parity at the next
step flips. If the parities agree with each other, the
two lifts contribute factors $1$ and $9$. Their sum is
10, which cancels the new denominator. If the parities
differ, the two factors are $3$ and $3$. Only $6/10$ of
the previous product remains. This is an exact accounting
identity (`Neighbors.product_step`) for every $t$ and $d$.
-/

theorem product_step (d n x : Nat) :
    product d (n+1) x + product d (n+1) (x+2^n) =
      (if Same d n x then 10 else 6) * product d n x := by
  have h (y : Nat) : walk n y%2=0 ∨ walk n y%2=1 := by omega
  have count (y : Nat) :
      scale (n+1) y = scale n y*3^(walk n y%2) ∧
      scale (n+1) (y+2^n) = scale n y*3^(1-walk n y%2) := by
    rw [scale,scale,scale,(binary_lifts ..).1,(binary_lifts ..).2,Nat.pow_add,Nat.pow_add]
    exact ⟨rfl,rfl⟩
  simp only [product,Nat.add_right_comm x (2^n) d,(count x).1,(count x).2,
    (count (x+d)).1,(count (x+d)).2,Nat.mul_mul_mul_comm (scale n x) _ (scale n (x+d)),
    ← Nat.mul_add]
  rw [Nat.mul_comm (scale n x*scale n (x+d))]
  split <;> rename_i e <;> unfold Same at e <;>
    rcases h x with a|a <;> rcases h (x+d) with b|b <;>
    rw [a,b] <;> first | rfl | omega

theorem three_rounds :
    tally 3 (banked 1 3) = 9 ∧ tally 3 (overlap 1 3) = 128 ∧
    tally 3 (product 1 3) = 396 := by decide +kernel

/-!
## Exercise 15.2

**Statement.** Why does the sum of the overlaps divided
by $10^t$ decrease weakly with $t$? Does this imply that
the sum of products increases?

<details class="proof" markdown="1">
<summary>Solution</summary>

The two children of a row split its weight in the ratio
$1:9$ in some order. Adding the smaller weight at each child
gives at most the smaller of the two sums. This works for
each pair separately. For products use `Neighbors.product_step`.
The normalized sum decreases weakly as well.

</details>
-/

end Collatz.Neighbors
