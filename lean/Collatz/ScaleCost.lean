import Std

/-!
# Comparing the cost of a segment with the scale of its meeting point

Suppose a visitor $m$ reaches the same target $y$ as the segment from $x$. We
will construct the visitor so that $(m+1)3^{r+2}=2^{r+1}(4y+1)$ for an integer
$r\ge0$ with $h\le r+e$. Combine this with the preceding estimate for $M>0$ to
eliminate $y$ (`LandingBalance.scale_cost_meet`).

$$
9(m+1)(4M)^e < 8(x+1)\bigl(3(M+1)\bigr)^e.
$$

The power now counts only **even** inputs. When $M>3$, each additional even
input tightens the upper bound on $m+1$ relative to $x+1$.
-/

namespace Collatz.LandingBalance

private theorem compare_powers {a b : Nat} (le : a ≤ b) :
    2^b * 3^a ≤ 3^b * 2^a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add, Nat.pow_add]
  calc
    _ = (2^a * 3^a) * 2^c := by ac_rfl
    _ ≤ (2^a * 3^a) * 3^c :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) c)
    _ = _ := by ac_rfl

theorem scale_cost_meet {M r h e y x m : Nat}
    (meet : (m+1)*3^(r+2) = 2^(r+1)*(4*y+1))
    (cost : 2^(h+e) * M^e * (y+1) ≤ 3^h * (M+1)^e * (x+1))
    (pos : 0 < M) (le : h ≤ r+e) :
    9 * (m+1) * (4*M)^e < 8 * (x+1) * (3*(M+1))^e := by
  have strict : 9 * (m+1) * 3^r < 8 * 2^r * (y+1) := by
    calc
      _ = (m+1) * 3^(r+2) := by rw [Nat.pow_add, show 3^2 = 9 by decide]; ac_rfl
      _ = 2^(r+1) * (4*y+1) := meet
      _ < 2^(r+1) * (4*(y+1)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
      _ = _ := by rw [Nat.pow_succ, show 8 = 2*4 by decide]; ac_rfl
  have cp : 0 < 2^h * 4^e * M^e :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos pos)
  apply Nat.lt_of_mul_lt_mul_right (a := 3^r * 2^h)
  calc
    _ = 9 * (m+1) * 3^r * (2^h * 4^e * M^e) := by rw [Nat.mul_pow]; ac_rfl
    _ < 8 * 2^r * (y+1) * (2^h * 4^e * M^e) := Nat.mul_lt_mul_of_pos_right strict cp
    _ = (8 * 2^(r+e)) * (2^(h+e) * M^e * (y+1)) := by
      rw [show 4 = 2*2 by decide, Nat.mul_pow, Nat.pow_add, Nat.pow_add]
      ac_rfl
    _ ≤ (8 * 2^(r+e)) * (3^h * (M+1)^e * (x+1)) := Nat.mul_le_mul_left _ cost
    _ = (2^(r+e) * 3^h) * (8 * (M+1)^e * (x+1)) := by ac_rfl
    _ ≤ (3^(r+e) * 2^h) * (8 * (M+1)^e * (x+1)) :=
      Nat.mul_le_mul_right _ (compare_powers le)
    _ = _ := by rw [Nat.pow_add, Nat.mul_pow]; ac_rfl

theorem scale_cost {M r h e y x m : Nat}
    (meet : (m+1)*3^(r+2) = 2^(r+1)*(4*y+1))
    (cost : 2^(h+e) * M^e * (y+1) ≤ 3^h * (M+1)^e * (x+1))
    (high : M ≤ m+1) (pos : 0 < M) (le : h ≤ r+e) :
    9 * M * (4*M)^e < 8 * (x+1) * (3*(M+1))^e := by
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 high))
    (scale_cost_meet meet cost pos le)

end Collatz.LandingBalance
