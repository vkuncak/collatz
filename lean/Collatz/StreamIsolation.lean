import Collatz.StreamBranches

/-!
# A large multiple of a power of two stands alone

Take a positive $a$. How close to $2^s a$ could a different
number $y$ be, if it uses at most $r$ rises in $s$ steps?
We claim
$$
           2^s\le 4^r\,|y-2^s a|.
$$
For a positive difference $z$, the first $s$ parities of
$y$ are those of $z$. Since $T^s(z)\ge1$ and a rise at most
doubles, $2^s\le 4^r z$.

For a negative difference $-z$, consider $w=2^s-z$.
If $0<z<2^s$, then $w$ fits in $s$ bits and shares the
first $s$ parities of $y$. With $u$ rises, the endpoint
$T^s(w)$ is an integer **strictly below** $3^u$. Hence
$$
  3^u(2^s-z)\le2^s T^s(w)\le2^s(3^u-1).
$$
In this direction we even get $2^s\le3^r z$.

Now let $s\ge4r$, with $r>0$. A number within distance
strictly below $3^r$ of $2^s a$ is above $2^{s-1}$. If it
is to reach 1 by $s+r$, it can use at most $r$ rises
in the first $s$ steps. But $4^r3^r<2^{4r}$. Therefore the
only possible success in that neighborhood is the multiple
itself (`Basin.isolated`).
-/

namespace Collatz.Basin

variable {s r a y z : Nat}

theorem above (z a s : Nat) (pos : 0<z) :
    2^s≤4^oddCount s (z+2^s*a)*z := by
  rw [(walk_lift s z a).2]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (walk_pos pos s))
    (FallClock.at_most_double pos s)

theorem below (p : 0<a) (pos : 0<z) (l : z<2^s) (eq : y+z=2^s*a) :
    2^s≤3^oddCount s y*z := by
  let w := 2^s-z
  have fit : w<2^s := by unfold w; omega
  have rep : y=w+2^s*(a-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Nat.mul_add,Nat.mul_one] at eq
    unfold w
    rw [show 1+k-1=k by omega]
    omega
  have e := TwoSided.backward s w
  have small : walk s w<3^oddCount s w :=
    Stream.available_valid (Stream.low_state false w s 0 fit)
  have b := Nat.mul_le_mul_left (2^s) small
  rw [Nat.mul_succ,Nat.mul_comm _ (3^_)] at b
  have t : 3^oddCount s w*2^s=3^oddCount s w*w+3^oddCount s w*z := by
    rw [← Nat.mul_add,show w+z=2^s by unfold w;omega]
  rw [rep,(walk_lift s w _).2]
  omega

theorem separated (p : 0<a) (few : oddCount s y≤r)
    (near : 4^r*z<2^s) (eq : y=z+2^s*a ∨ y+z=2^s*a) : z=0 := by
  apply Classical.byContradiction
  intro ne
  have pos : 0<z := by omega
  apply Nat.not_le_of_gt near
  rcases eq with rfl|eq
  · exact Nat.le_trans (above _ _ _ pos) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) few))
  · have l : z<2^s := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) near
    exact Nat.le_trans (below p pos l eq) (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) few)))

theorem few (p : 0<r) (big : 2^s≤2*y) (yes : Within (s+r) y) : oddCount s y≤r := by
  have height := largest ((consume s p y).mp yes)
  have bound := Nat.le_trans (TwoSided.backward s y) (Nat.mul_le_mul_left _ height)
  have le : 2^s*3^oddCount s y≤2^s*2^(r+1) := by
    rw [Nat.pow_succ',Nat.mul_left_comm (2^s) 2,Nat.mul_comm (2^s) (3^_)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ big)
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ bound)
  have strict := Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_left le (Nat.two_pow_pos _))
    (Nat.pow_lt_pow_left (by decide : 2<3) (Nat.succ_ne_zero r))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp strict)

theorem isolated (p : 0<a) (q : 0<r) (long : 4*r≤s) (yes : Within (s+r) y)
    (l : y<2^s*a+3^r) (u : 2^s*a<y+3^r) : y=2^s*a := by
  have room : 4^r*3^r<2^s := by
    rw [← Nat.mul_pow]
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) long)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (Nat.ne_zero_of_lt q)
  have b : 2*3^r≤4^r*3^r :=
    Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2≤4^1) (Nat.pow_le_pow_right (by decide) q))
  have g := Nat.le_mul_of_pos_right (2^s) p
  have f := few q (by omega) yes
  rcases Nat.le_total y (2^s*a) with e|e
  · have t := separated p f (Nat.lt_trans
      (Nat.mul_lt_mul_of_pos_left (show 2^s*a-y<3^r by omega) (Nat.pow_pos (by decide))) room)
      (.inr (by omega))
    omega
  · have t := separated p f (Nat.lt_trans
      (Nat.mul_lt_mul_of_pos_left (show y-2^s*a<3^r by omega) (Nat.pow_pos (by decide))) room)
      (.inl (by omega))
    omega

end Collatz.Basin
