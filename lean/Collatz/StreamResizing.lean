import Collatz.StreamBudgetChoice

/-!
# Where the replacement lives

Take a start in the first period $0\le x<2^d3^R$.
Its height is below $3^{h+R}$. A replacement $v$ with
$h+j$ rises at date $d+i$ must therefore satisfy
$$
                      0\le v<2^{d+i}3^{R-j}.
$$
This is exactly a first period for its remaining test.
For **fixed** $i,j$, different ordinary winners $x$
give different replacements. Indeed $v$ determines the
height, and there is at most one ordinary winner at
that date and height. Thus replacing inputs uses up
one ternary digit per extra rise, even when the number
of bits increases.
-/

namespace Collatz.Credit

open Multiplier

variable {d r x v i j : Nat}

theorem within (b : x<stride d r) (a : j≤r) (e : walk (d+i) v=walk d x)
    (k : oddCount (d+i) v=oddCount d x+j) : v<stride (d+i) (r-j) := by
  have l := block_ceiling b
  have m := TwoSided.backward (d+i) v
  rw [e,k] at m
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(oddCount d x+j))
  apply Nat.lt_of_le_of_lt m
  have g := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos (d+i))
  rw [stride,Nat.mul_left_comm (3^_),← Nat.pow_add,Nat.add_assoc,
    Nat.add_sub_of_le a]
  rw [Nat.pow_add 3 (oddCount d x)]
  exact g

def Link (d r x i j v : Nat) :=
  2^i≤3^j ∧ j≤r ∧ walk (d+i) v=walk d x ∧
  oddCount (d+i) v=oddCount d x+j ∧
  v<stride (d+i) (r-j) ∧ ¬byRises (d+i) (r-j) v

theorem link (b : x<stride d r) (p : ¬Loss x d) : ∃ i j v, Link d r x i j v := by
  obtain ⟨v,s,e,w,l,a,k,h⟩ := backup p r
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨j,f⟩ := Nat.exists_eq_add_of_le a
  have g : j≤r := by omega
  refine ⟨i,j,v,?_,g,e,f,within b g e f,?_⟩
  · have y : 3^oddCount d x*2^(d+i)≤3^oddCount (d+i) v*2^d := by
      rcases w with ⟨rfl,q⟩|w
      · rw [q];exact Nat.le_refl _
      unfold Wins Prefer at w
      omega
    rw [f,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,
      Nat.mul_right_comm (3^oddCount d x) (3^j)] at y
    exact Nat.le_of_mul_le_mul_left y
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))
  rwa [f,Nat.add_sub_add_left] at h

theorem Link.injective {y : Nat} (m : Link d r x i j v) (n : Link d r y i j v)
    (p : ¬Loss x d) (q : ¬Loss y d) : x=y :=
  one_per_height p q (m.2.2.1.symm.trans n.2.2.1)

theorem five_eight (p : 2^i≤3^j) : 5*i≤8*j := by
  have h := Nat.pow_le_pow_left p 5
  rw [← Nat.pow_mul,Nat.mul_comm i,← Nat.pow_mul,Nat.mul_comm j,Nat.pow_mul 3] at h
  have g := Nat.le_trans h (Nat.pow_le_pow_left (show 3^5≤2^8 by decide) j)
  rw [← Nat.pow_mul] at g
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g

end Collatz.Credit
