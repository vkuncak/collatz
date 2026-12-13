import Collatz.Canonical
import Collatz.Sparse.Small

/-!
# Prefix restrictions at a least positive counterexample

Suppose $m$ is the least positive integer that never reaches 1. Every value on
its path is at least $m$. Even inputs drop immediately and inputs above 1
congruent to 1 modulo 4 drop within two steps. Thus $m=4n-1$ for some $n>0$.
Two shortcut steps take it to $9n-1$.

Count the balance from this section point. It stays at least $-1$, is
nonnegative from time 2 and positive from time 5 (`Record.minimum_deficit`).
The first record uses the word $1$ or $011$ (`Record.minimum_first_record`).
Moreover $n$ is the least index failing to reach zero for the record map
(`Record.minimum_projects`).
-/

namespace Collatz.Record

set_option exponentiation.threshold 317

private theorem power_prefix {x t : Nat} (big : ∀ i, 16384 ≤ walk i x) :
    2^(200*t) * (walk t x)^200 ≤ 2^(317*oddCount t x) * x^200 := by
  induction t with
  | zero => simp [walk, orbit, oddCount]
  | succ t ih =>
    let y := walk t x
    have bound : 16384 ≤ y := big t
    have step : 2^200 * (T y)^200 ≤ 2^(317*(y%2)) * y^200 := by
      rw [← Nat.mul_pow]
      by_cases h : y%2 = 0
      · rw [show 2*T y = y by rw [T,ite_eq_left h]; omega,h]
        simp
      have p := Nat.pow_le_pow_left
        (show 16384*(2*T y) ≤ 49153*y by rw [T,ite_eq_right h]; omega) 200
      rw [Nat.mul_pow, Nat.mul_pow 49153] at p
      rw [show y%2 = 1 by omega, Nat.mul_one]
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 16384) (n := 200) (by decide))
      apply Nat.le_trans p
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide +kernel)
    have e : oddCount (t+1) x = oddCount t x + y%2 := by
      rw [oddCount_add]
      simp [y,oddCount]
    have a := Nat.mul_le_mul_left (2^(200*t)) step
    have b := Nat.mul_le_mul_left (2^(317*(y%2))) ih
    rw [Nat.mul_left_comm (2^(200*t)) (2^(317*(y%2)))] at a
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_assoc,e,Nat.mul_add,Nat.pow_add,
        Nat.mul_comm (2^(317*oddCount t x)),Nat.mul_assoc,walk,orbit_succ]
    exact Nat.le_trans a b

/-- No additive loss in the parity bound if the initial point is a minimum. -/
theorem minimum_score {m : Nat} (pos : 0 < m) (fails : ¬ Reaches T m 1)
    (prior : ∀ y, 0 < y → y < m → Reaches T y 1) (t : Nat) :
    200*t ≤ 317*oddCount t m := by
  have low (i : Nat) : m ≤ walk i m := by
    apply Nat.le_of_not_lt
    intro h
    exact fails (Reaches.trans ⟨i,rfl⟩ (prior _ (walk_pos pos i) h))
  have big : 16384 ≤ m :=
    Nat.le_of_not_lt fun h => fails (Sparse.small_reaches pos (Nat.le_of_lt h))
  have p := power_prefix (x := m) (t := t) (fun i => Nat.le_trans big (low i))
  have b := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (low t) 200)) p
  have c := Nat.le_of_mul_le_mul_right b (Nat.pow_pos pos)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c

/-- From x = 9n−1, at most one even step in excess is possible. Only
the first step can have a deficit, and after four steps all excesses
are strictly positive. -/
theorem minimum_deficit {m : Nat} (pos : 0 < m) (fails : ¬ Reaches T m 1)
    (prior : ∀ y, 0 < y → y < m → Reaches T y 1) :
    ∃ n, 0 < n ∧ m = 4*n-1 ∧ walk 2 m = Nine.point n ∧
      ∀ t, 200*(t+2) ≤ 317*(oddCount t (Nine.point n)+2) ∧
        -1 ≤ excess t (Nine.point n) ∧
        (2 ≤ t → 0 ≤ excess t (Nine.point n)) ∧
        (5 ≤ t → 0 < excess t (Nine.point n)) := by
  have score := minimum_score pos fails prior
  have two := score 2
  have bits : m%2 = 1 ∧ T m%2 = 1 := by
    simp only [oddCount] at two
    omega
  have first : T m = (3*m+1)/2 := by rw [T,ite_eq_right (by omega)]
  obtain ⟨n,hn,eq⟩ : ∃ n, 0 < n ∧ m+1 = 4*n := ⟨(m+1)/4,by omega,by omega⟩
  have e : walk 2 m = Nine.point n := by
    have := Nine.point_eq hn
    change T (T m) = _
    rw [T,ite_eq_right (by omega)]
    omega
  refine ⟨n,hn,by omega,e,?_⟩
  intro t
  have h := score (2+t)
  rw [oddCount_add,e,show oddCount 2 m = 2 by simp [oddCount,bits.1,bits.2]] at h
  unfold excess
  omega

/-- The first record is already on one of the two growing branches.
The corresponding parity words are 1 and 011. -/
theorem minimum_first_record {m : Nat} (pos : 0 < m) (fails : ¬ Reaches T m 1)
    (prior : ∀ y, 0 < y → y < m → Reaches T y 1) :
    ∃ n, 0 < n ∧ m = 4*n-1 ∧ walk 2 m = Nine.point n ∧
      ((n%2 = 0 ∧ gap (Nine.point n) = 1 ∧ 2*step n = 3*n) ∨
       (n%8 = 7 ∧ gap (Nine.point n) = 3 ∧ 8*step n = 9*n+1)) := by
  obtain ⟨n,hn,eq,e,h⟩ := minimum_deficit pos fails prior
  refine ⟨n,hn,eq,e,?_⟩
  by_cases ev : n%2 = 0
  · have c := canonical (n := n) (s := 0) (u := 3*n-1) (by simp) (by omega)
    simp only [Nat.pow_zero,Nat.one_mul] at c
    exact .inl ⟨ev,c.1,by omega⟩
  have hx := Nine.point_eq hn
  have he : Nine.point n%2 = 0 := by omega
  have sc := (h 3).1
  simp only [oddCount] at sc
  have bit : T (Nine.point n)%2 = 1 ∧ T (T (Nine.point n))%2 = 1 := by omega
  have mod8 : n%8 = 7 := by
    rw [T,ite_eq_left he] at bit
    rw [T,ite_eq_right (by omega)] at bit
    omega
  have c := canonical (n := n) (s := 1) (u := (3*n-1)/4) (by simp; omega) (by omega)
  simp only [Nat.pow_one] at c
  exact .inr ⟨mod8,c.1,by omega⟩



/-- The minimum failed record index is the image of the least
positive failed shortcut input under m ↦ (m+1)/4. -/
theorem minimum_projects {m n : Nat} (pos : 0 < m) (fails : ¬ Reaches T m 1)
    (prior : ∀ y, 0 < y → y < m → Reaches T y 1) (eq : m = 4*n-1) :
    ¬ Reaches step n 0 ∧ ∀ j, j < n → Reaches step j 0 := by
  have pair (j : Nat) (hj : 0 < j) : walk 2 (4*j-1) = Nine.point j := by
    have := Nine.point_eq hj
    change T (T (4*j-1)) = _
    have a : T (4*j-1) = 6*j-1 := by rw [T,ite_eq_right (by omega)]; omega
    rw [a,T,ite_eq_right (by omega)]
    omega
  constructor
  · intro bad
    apply fails
    apply Reaches.trans _ ((step_reaches_iff n).mp bad)
    exact ⟨2,eq.symm ▸ pair n (by omega)⟩
  intro j lt
  by_cases z : j = 0
  · exact ⟨0,z⟩
  obtain ⟨t,h⟩ := prior (4*j-1) (by omega) (by omega)
  apply (step_reaches_iff j).mpr
  refine ⟨t,?_⟩
  rw [← pair j (by omega),walk,orbit_comm,h]
  rfl

end Collatz.Record
