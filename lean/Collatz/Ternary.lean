import Collatz.Lift

/-!
# Moving the endpoint of an actual word

Fix any finite initial parity word by keeping the input unchanged
modulo $2^n$. A multiple of $3^d$ in the displacement also preserves
ternary information. `terminating_lift` gives arbitrarily large
convergent starts $x+2^n3^d m$ in that progression. A finite observation
can therefore be shared by a convergent path even if it looks unusual.

Powers of two times any unit visit every unit residue modulo 3^d.
We use natural numbers throughout. The arithmetic statement gives
an *upward* lift, with an arbitrarily large lift parameter.
-/

namespace Collatz
namespace Ternary

theorem period (k : Nat) :
    ∃ u : Nat, u % 3 = 1 ∧ 2^(2 * 3^k) = 1 + 3^(k+1)*u := by
  induction k with
  | zero => exact ⟨1, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, eq⟩ := ih
    let p := 3^k
    refine ⟨u + 3 * (p*u*u + p*p*u*u*u), by omega, ?_⟩
    rw [Nat.pow_succ 3 k, ← Nat.mul_assoc, Nat.pow_mul, eq]
    simp only [Nat.pow_succ 3, p]
    grind

theorem unit (n y : Nat) (hy : y % 3 ≠ 0) : 2^n * y % 3 ≠ 0 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_mod]
    omega

private theorem same_digit {a b p r : Nat} (h : a % 3 = b % 3) :
    (r + p*a) % (p*3) = (r + p*b) % (p*3) := by
  conv => lhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div a 3]
  conv => rhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div b 3]
  rw [Nat.mul_add, Nat.mul_add p (b % 3), ← Nat.add_assoc, ← Nat.add_assoc,
    ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, h]

/-- Full coverage with a bounded exponent. -/
theorem log_exists (k x y : Nat) (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    ∃ w < 2*3^k, 2^w * y % 3^(k+1) = x % 3^(k+1) := by
  induction k with
  | zero =>
    by_cases he : y % 3 = x % 3
    · exact ⟨0, by decide, by simpa⟩
    · exact ⟨1, by decide, by simp; omega⟩
  | succ k ih =>
    obtain ⟨w, hw, eq⟩ := ih
    obtain ⟨u, hu, ep⟩ := period k
    let p := 3^(k+1)
    let b := 2*3^k
    let r := x % p
    let a := 2^w*y / p
    have e0 : 2^w*y = r + p*a := by
      unfold r a p
      rw [← eq, Nat.mod_add_div]
    have step (t i : Nat) (ht : 2^t*y = r + p*i) :
        ∃ j, 2^(t+b)*y = r + p*j ∧ j%3 = (i + x%3)%3 := by
      refine ⟨i + (2^t*y)*u, ?_, ?_⟩
      · rw [Nat.pow_add, show 2^b = 1 + p*u from ep, Nat.mul_right_comm, ht]
        grind
      · have he : 2^t*y % 3 = x % 3 := by
          rw [ht, show p = 3^k*3 from Nat.pow_succ .., Nat.mul_right_comm]
          have hr : r % 3 = x % 3 := Nat.mod_mod_of_dvd x
            ⟨3^k, by unfold p; rw [Nat.pow_succ, Nat.mul_comm]⟩
          omega
        rw [Nat.add_mod i, Nat.mul_mod, he, hu]
        omega
    obtain ⟨a₁, e1, h1⟩ := step _ _ e0
    obtain ⟨a₂, e2, h2⟩ := step _ _ e1
    have hs : a%3 = x/p%3 ∨ a₁%3 = x/p%3 ∨ a₂%3 = x/p%3 := by
      rw [h2, Nat.add_mod a₁, h1, Nat.add_mod a]
      have h : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
      have h' : x%3 = 1 ∨ x%3 = 2 := by omega
      rcases h with h|h|h <;> rcases h' with hh|hh <;> rw [h, hh] <;> omega
    have finish (t i : Nat) (ht : 2^t*y = r + p*i) (hi : i%3 = x/p%3) :
        2^t*y % 3^(k+1+1) = x % 3^(k+1+1) := by
      rw [Nat.pow_succ 3 (k+1), ht, same_digit hi, show r + p*(x/p) = x from Nat.mod_add_div ..]
    rw [Nat.pow_succ 3 k, ← Nat.mul_assoc]
    change ∃ w' < b*3, _
    change w < b at hw
    rcases hs with h|h|h
    · exact ⟨_, by exact Nat.lt_of_lt_of_le hw (by omega), finish _ _ e0 h⟩
    · exact ⟨w+b, by omega, finish _ _ e1 h⟩
    · exact ⟨w+b+b, by omega, finish _ _ e2 h⟩

private theorem even_tail (t y : Nat) (hy : 0 < y) :
    walk t (2^t*y) = y ∧ oddCount t (2^t*y) = 0 ∧
    ∀ i < t, y < walk i (2^t*y) := by
  induction t with
  | zero => simp [walk,orbit,oddCount]
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^t), Nat.mul_assoc]
    have e : T (2*(2^t*y)) = 2^t*y := by simp [T]
    refine ⟨?_, ?_, ?_⟩
    · exact (congrArg (walk t) e).trans ih.1
    · rw [oddCount, e, ih.2.1]; simp
    · rintro (_|i) hi
      · have := Nat.mul_le_mul_right y (show 1 ≤ 2^t from Nat.pow_pos (by decide))
        simp only [walk,orbit]; omega
      · change y < walk i (T _)
        rw [e]; exact ih.2.2 _ (by omega)

/-- The location of the single odd input is w. Three spare steps ensure
strict first passage from above, including the case y = 1. -/
theorem one_odd {t w y z : Nat} (hy : 0 < y) (hw : w+3 ≤ t)
    (eq : 3*z + 2^w = 2^t*y) :
    walk t z = y ∧ oddCount t z = 1 ∧ ∀ i < t, y < walk i z := by
  induction w generalizing t z with
  | zero =>
    obtain _|s := t
    · omega
    rw [Nat.pow_zero, Nat.pow_succ, Nat.mul_right_comm] at eq
    have par : z % 2 = 1 := by omega
    have e : T z = 2^s*y := by rw [T,par,ite_eq_right (by decide)]; omega
    obtain ⟨a,b,c⟩ := even_tail s y hy
    refine ⟨(congrArg (walk s) e).trans a, by rw [oddCount,par,e,b], ?_⟩
    rintro (_|i) hi
    · have := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ s by omega))
      change 4*y ≤ 2^s*y at this
      change y < z
      omega
    · change y < walk i (T _)
      rw [e]; exact c i (by omega)
  | succ w ih =>
    obtain _|s := t
    · omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm (2^s)] at eq
    have par : z % 2 = 0 := by omega
    have e : T z = z/2 := by simp [T,par]
    obtain ⟨a,b,c⟩ := ih (t := s) (z := z/2) (by omega) (by omega)
    refine ⟨(congrArg (walk s) e).trans a, by rw [oddCount,par,e,b], ?_⟩
    rintro (_|i) hi
    · have := c 0 (by omega)
      change y < z/2 at this
      change y < z
      omega
    · change y < walk i (T _)
      rw [e]; exact c i (by omega)

private theorem raise {a b p : Nat} (_hp : 0 < p)
    (eq : a%p = b%p) (h : b < a) : ∃ m, a = b+p*m := by
  have ha := Nat.mod_add_div a p
  have hb := Nat.mod_add_div b p
  have hle : b/p ≤ a/p := Nat.div_le_div_right (Nat.le_of_lt h)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hle
  rw [hm,Nat.mul_add] at ha
  exact ⟨m, by omega⟩

/-- For each sufficiently large exact time, change just the higher
ternary digits to hit y for the first time with exactly one odd input. -/
theorem passage (k z y B : Nat) (hy : y%3 ≠ 0) :
    ∃ L, ∀ t ≥ L, ∃ m, B < m ∧ walk t (z+3^k*m) = y ∧
      oddCount t (z+3^k*m) = 1 ∧ ∀ i < t, y < walk i (z+3^k*m) := by
  let b := 2*3^k
  let C := 2^b + 3*(z + 3^k*B)
  refine ⟨b+2+C, ?_⟩
  intro t ht
  have big : C < 2^t*y := by
    have h := Nat.mul_le_mul_left (2^t) (show 1 ≤ y by omega)
    have := Nat.lt_two_pow_self (n := t)
    omega
  have nonneg := Nat.zero_le (3^k*B)
  have nonneg' := Nat.zero_le (2^b)
  let x := 2^t*y - 3*z
  have eq : 2^t*y = x + 3*z := (Nat.sub_add_cancel (by unfold C at big; omega)).symm
  have hx := unit t y hy
  rw [eq] at hx
  obtain ⟨w, hw, ew⟩ := log_exists k x 1 (by omega) (by decide)
  rw [Nat.mul_one] at ew
  change w < b at hw
  have h := Nat.pow_lt_pow_right (by decide : 1 < 2) hw
  unfold C at big
  obtain ⟨m,em⟩ := raise (by exact Nat.pow_pos (by decide)) ew.symm (by omega)
  rw [Nat.pow_succ, Nat.mul_right_comm] at em
  have bm : B < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3^k)
    omega
  have hw3 : w + 3 ≤ t := Nat.le_trans (by omega : w+3 ≤ b+2) (Nat.le_trans (Nat.le_add_right _ C) ht)
  exact ⟨m,bm,one_odd (w := w) (by omega) hw3 (by omega)⟩

/-- Preserve the n-bit prefix and d ternary digits, then spend exactly
one more odd step. All earlier inputs are strictly above the target. -/
theorem prescribed (n d x y B : Nat) (hy : y%3 ≠ 0) :
    ∃ L, ∀ t ≥ L, ∃ m, B < m ∧
      let a := x + 2^n*(3^d*m)
      walk (n+t) a = y ∧ oddCount (n+t) a = oddCount n x + 1 ∧
      ∀ i < n+t, y < walk i a := by
  obtain ⟨L,hL⟩ := passage (oddCount n x + d) (walk n x) y (B+y) hy
  refine ⟨L, ?_⟩
  intro t ht
  obtain ⟨m,hm,e,o,s⟩ := hL t ht
  rw [Nat.pow_add,Nat.mul_assoc] at e o s
  obtain ⟨a,b⟩ := walk_lift n x (3^d*m)
  refine ⟨m, by omega, ?_⟩
  dsimp only
  have add (i j v : Nat) : walk (i+j) v = walk j (walk i v) := orbit_add T i j v
  rw [add, oddCount_add, b, a, e, o]
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  by_cases hi' : n ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [add, a]
    exact s j (by omega)
  · have eq : 2^n * (3^d*m) = 2^i * (2^(n-i) * (3^d*m)) := by
      rw [← Nat.mul_assoc (2^i), ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [eq, (walk_lift i x _).1]
    have up (p a : Nat) (hp : 0 < p) : a ≤ p*a := by
      simpa using Nat.mul_le_mul_right a (show 1 ≤ p from hp)
    have hm₁ := up (3^d) m (Nat.pow_pos (by decide))
    have hm₂ := up (2^(n-i)) (3^d*m) (Nat.pow_pos (by decide))
    have hm₃ := up (3^(oddCount i x)) (2^(n-i)*(3^d*m)) (Nat.pow_pos (by decide))
    omega

end Ternary

theorem terminating_lift (n d x B : Nat) :
    ∃ m : Nat, B < m ∧ Reaches T (x + 2^n * (3^d * m)) 1 := by
  obtain ⟨L,h⟩ := Ternary.prescribed n d x 1 B (by decide)
  obtain ⟨m,b,e,_⟩ := h L (Nat.le_refl _)
  exact ⟨m,b,n+L,e⟩

end Collatz
