import Collatz.StreamSquaring
import Collatz.StreamBandTest

/-!
# Even a one-bit answer can need every input

Supply all $k$ low bits at once, and use an implicit leading
one as in [Chapter 70](Chapter70.html). To decide whether the
final height reaches $3^B$ with $1\le B\le k$, **every one**
of the $k$ input wires matters. For each position $i$ we can
find a pair of inputs differing just at $i$ with opposite answers.
This applies to the no-drop test too.

Choose the lower $i$ bits with $h=\min(i,B-1)$ rises. The next
input bit chooses between a rise and a fall. After a rise one
can force yes with $B-h-1$ further bits. After a fall this many
bits do not suffice, no matter which ones we choose. Thus some
common high continuation distinguishes the two choices.
-/

namespace Collatz.Fusion

open Collatz.Bands

theorem force_distinguishes {r h i c y B n : Nat} (limit : n≤r)
    (diff : ¬(B≤h+n ↔ B≤i+n)) :
    ∃ u, u<2^r ∧ ¬(test r h c B u ↔ test r i y B u) := by
  apply Classical.byContradiction
  intro none
  have eq : test r h c B=test r i y B := by
    funext u
    apply propext
    rw [← suffix r h c B u,← suffix r i y B u]
    apply Classical.byContradiction
    exact fun bad => none ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _),bad⟩
  apply diff
  rw [← force_iff (c:=c) limit,← force_iff (c:=y) limit,CanForce,CanForce,eq]

/-- With the implicit leading one, compare the output to the threshold $3^B$. -/
def high (k B a : Nat) := 3^B≤walk k (2^k+a)

theorem sensitive {k i B : Nat} (p : 0<B) (top : B≤k) (bit : i<k) :
    ∃ a u, a<2^i ∧ u<2^(k-(i+1)) ∧
      ¬(high k B (a+2^(i+1)*u) ↔ high k B (a+2^i+2^(i+1)*u)) := by
  let h := min i (B-1)
  obtain ⟨a,small,ha⟩ := Pairs.any_count (Nat.min_le_left i (B-1))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le bit
  have le : B-h-1≤r := by unfold h; omega
  have lo : a<2^(i+1) := by rw [Nat.pow_succ]; omega
  have hi : a+2^i<2^(i+1) := by rw [Nat.pow_succ]; omega
  have different : ¬(B≤oddCount (i+1) a+(B-h-1) ↔
      B≤oddCount (i+1) (a+2^i)+(B-h-1)) := by
    have e := walk_lift i a 1
    simp only [Nat.mul_one] at e
    rw [oddCount_add,oddCount_add i 1 (a+_),e.1,e.2,ha]
    have odd := WordGrowth.odd_three_pow h
    simp only [oddCount,Nat.add_zero]
    unfold h at *
    omega
  obtain ⟨u,l,t⟩ := force_distinguishes (c:=walk (i+1) a) (y:=walk (i+1) (a+2^i))
    le different
  refine ⟨a,u,small,by rwa [Nat.add_sub_cancel_left],?_⟩
  unfold high
  rwa [observes lo l,observes hi l]

end Collatz.Fusion
