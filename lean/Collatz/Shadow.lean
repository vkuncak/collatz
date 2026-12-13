import Std

/-!
# A bound on inverse paths with nonzero signed disagreement

A signed difference carries information that its absolute value loses.
Consider a sequence of backwards updates from a nonzero integer $v$. Each
update from $w$ to $z$ satisfies either $3z=2w$ or $z=2w-1$. The first
equation also imposes divisibility. The relation (`Record.Shadow`) records the
starting and ending differences and the two counts.

If $0<|v|\le2^s$, and we use the first update $i>0$ times and the second $j$
times, then $i<2(s+j)$ (`Record.Shadow.sharp`). The sign of $v$ is
unrestricted.
-/

namespace Collatz.Record

/-- An inverse path of signed discrepancies, with the odd and even inverse steps
counted separately. -/
inductive Shadow : Nat → Nat → Int → Int → Prop where
  | refl (v : Int) : Shadow 0 0 v v
  | odd {i j v w z} (h : Shadow i j v w) (e : 3*z = 2*w) : Shadow (i+1) j v z
  | even {i j v w z} (h : Shadow i j v w) (e : z = 2*w-1) : Shadow i (j+1) v z

namespace Shadow

variable {i j s d : Nat} {v w : Int}

theorem bound (h : Shadow i j v w) (hv : v ≠ 0) :
    w ≠ 0 ∧ 3^i * w.natAbs ≤ 2^i * 3^j * v.natAbs := by
  induction h with
  | refl v => exact ⟨hv, by simp⟩
  | @odd i j v w z _ e ih =>
    obtain ⟨hw,b⟩ := ih hv
    have step : 3*z.natAbs = 2*w.natAbs := by omega
    refine ⟨by omega, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, step, Nat.pow_succ']
    calc
      _ = 2*(3^i*w.natAbs) := by ac_rfl
      _ ≤ 2*(2^i*3^j*v.natAbs) := Nat.mul_le_mul_left _ b
      _ = _ := by ac_rfl
  | @even i j v w z _ e ih =>
    obtain ⟨hw,b⟩ := ih hv
    have step : z.natAbs ≤ 3*w.natAbs := by omega
    refine ⟨by omega, ?_⟩
    rw [Nat.pow_succ']
    calc
      _ ≤ 3^i*(3*w.natAbs) := Nat.mul_le_mul_left _ step
      _ = 3*(3^i*w.natAbs) := by ac_rfl
      _ ≤ 3*(2^i*3^j*v.natAbs) := Nat.mul_le_mul_left _ b
      _ = _ := by ac_rfl

/-- The exact obstruction before rounding to a linear inequality. -/
theorem necessary (h : Shadow i j v w) (hv : v ≠ 0) (hs : v.natAbs ≤ 2^s) :
    3^i ≤ 3^j * 2^(i+s) := by
  obtain ⟨hw,b⟩ := h.bound hv
  calc
    _ ≤ 3^i * w.natAbs := Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hw)
    _ ≤ 2^i * 3^j * v.natAbs := b
    _ ≤ 2^i * 3^j * 2^s := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [Nat.pow_add]; ac_rfl

/-- Comparing 3² with 2³ saves an extra s over the bound 3(s+j). -/
theorem linear (h : Shadow i j v w) (hv : v ≠ 0) (hs : v.natAbs ≤ 2^s)
    (pos : 0 < i) : i < 2*s+3*j := by
  apply Nat.lt_of_not_ge
  intro le
  have a := h.necessary hv hs
  have b : 3^(i-j) ≤ 2^(i+s) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 3) (n := j) (by decide))
    rw [← Nat.pow_add, Nat.add_sub_of_le (show j ≤ i by omega)]
    exact a
  have bad : (3^2)^(i-j) ≤ (2^3)^(i-j) := by
    rw [← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul, ← Nat.pow_mul 2]
    apply Nat.le_trans (Nat.pow_le_pow_left b 2)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.not_lt.mpr bad (Nat.pow_lt_pow_left (by decide) (by omega))

theorem impossible (h : Shadow i j v w) (hv : v ≠ 0) (hs : v.natAbs ≤ 2^s)
    (hd : s+j ≤ d) (hi : 3*d ≤ i) (hp : 1 ≤ d) : False := by
  have := h.linear hv hs (by omega)
  omega

end Shadow
end Collatz.Record
namespace Collatz.Record.Shadow

variable {i j s d : Nat} {v w : Int}

/-- A squared size. A negative input 1 mod 3 stays in that class under
even inverses and admits no odd inverse. The exceptional size at −6
makes both odd steps in −9 → −6 → −4 tight. -/
def size (v : Int) : Nat :=
  if 0 < v then 4*v.natAbs^2
  else if v%3 = 1 then 8 else if v = -6 then 50 else (v.natAbs+1)^2

private theorem size_le (hv : v ≠ 0) : size v ≤ 4*v.natAbs^2 := by
  have a := Nat.pow_le_pow_left (show 1 ≤ v.natAbs by omega) 2
  have b := Nat.pow_le_pow_left (show v.natAbs+1 ≤ 2*v.natAbs by omega) 2
  rw [Nat.mul_pow] at b
  unfold size
  split
  · exact Nat.le_refl _
  split
  · have := Nat.pow_le_pow_left (show 2 ≤ v.natAbs by omega) 2
    omega
  split
  · subst v; decide
  omega

private theorem size_ge (hv : 2 ≤ v.natAbs) : 8 ≤ size v := by
  have := Nat.pow_le_pow_left hv 2
  have := Nat.pow_le_pow_left (show 3 ≤ v.natAbs+1 by omega) 2
  unfold size
  split <;> repeat' first | split | omega

private theorem size_even (hv : v ≠ 0) (e : w = 2*v-1) :
    size w ≤ 4*size v := by
  by_cases p : 0 < v
  · simp only [size,ite_eq_left p,ite_eq_left (show 0 < w by omega)]
    have h := Nat.pow_le_pow_left (show w.natAbs ≤ 2*v.natAbs by omega) 2
    rw [Nat.mul_pow] at h
    omega
  simp only [size,ite_eq_right p,ite_eq_right (show ¬ 0 < w by omega),ite_eq_right (show w ≠ -6 by omega)]
  by_cases r : v%3 = 1
  · rw [ite_eq_left r,ite_eq_left (show w%3=1 by omega)]
    decide
  rw [ite_eq_right r,ite_eq_right (show w%3≠1 by omega)]
  split
  · subst v; subst w; decide
  rw [show w.natAbs+1 = 2*(v.natAbs+1) by omega,Nat.mul_pow]
  exact Nat.le_refl _

private theorem size_odd (hv : v ≠ 0) (e : 3*w = 2*v) :
    2*size w ≤ size v := by
  by_cases p : 0 < v
  · simp only [size,ite_eq_left p,ite_eq_left (show 0 < w by omega)]
    have h := Nat.pow_le_pow_left (show 3*w.natAbs ≤ 2*v.natAbs by omega) 2
    rw [Nat.mul_pow,Nat.mul_pow] at h
    omega
  by_cases small : -9 ≤ v
  · rcases (show (v = -3 ∧ w = -2) ∨ (v = -6 ∧ w = -4) ∨ (v = -9 ∧ w = -6)
          by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  simp only [size,ite_eq_right p,ite_eq_right (show ¬ 0 < w by omega),ite_eq_right (show v%3≠1 by omega),
    ite_eq_right (show v ≠ -6 by omega),ite_eq_right (show w ≠ -6 by omega)]
  split
  · have := Nat.pow_le_pow_left (show 4 ≤ v.natAbs+1 by omega) 2
    omega
  have h := Nat.pow_le_pow_left (show 13*(w.natAbs+1) ≤ 9*(v.natAbs+1) by omega) 2
  rw [Nat.mul_pow,Nat.mul_pow] at h
  omega

theorem size_bound (h : Shadow i j v w) (hv : v ≠ 0) :
    (0 < i → 2 ≤ w.natAbs) ∧ 2^i * size w ≤ 4^j * size v := by
  induction h with
  | refl v => exact ⟨by omega, by simp⟩
  | @odd i j v w z h e ih =>
    have hw := (h.bound hv).1
    refine ⟨by omega, ?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (size_odd hw e)) (ih hv).2
  | @even i j v w z h e ih =>
    have hw := (h.bound hv).1
    obtain ⟨large,b⟩ := ih hv
    refine ⟨by omega, ?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc]
    have a := Nat.mul_le_mul_left (2^i) (size_even hw e)
    rw [Nat.mul_left_comm] at a
    exact Nat.le_trans a (Nat.mul_le_mul_left _ b)

/-- The coefficient two is optimal in the limit, by the cycle below. -/
theorem sharp (h : Shadow i j v w) (hv : v ≠ 0) (hs : v.natAbs ≤ 2^s)
    (pos : 0 < i) : i < 2*(s+j) := by
  obtain ⟨large,b⟩ := h.size_bound hv
  have p : 2^(i+3) ≤ 2^(2*(s+j)+2) := by
    calc
      _ = 2^i * 8 := Nat.pow_add 2 i 3
      _ ≤ 2^i * size w := Nat.mul_le_mul_left _ (size_ge (large pos))
      _ ≤ 4^j * size v := b
      _ ≤ 4^j * (4*v.natAbs^2) := Nat.mul_le_mul_left _ (size_le hv)
      _ ≤ 4^j * (4*(2^s)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2))
      _ = _ := by
        rw [Nat.pow_add, Nat.pow_mul 2 2, Nat.pow_add 4, ← Nat.pow_mul 2 s, Nat.mul_comm s 2,
            Nat.pow_mul]
        change 4^j*(4*4^s) = 4^s*4^j*4
        ac_rfl
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p
  omega

theorem cycle (n : Nat) : Shadow (2*n) n (-9) (-9) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [Nat.mul_succ]
    exact ((ih.odd (z := -6) (by decide)).odd (z := -4) (by decide)).even (by decide)

end Collatz.Record.Shadow
