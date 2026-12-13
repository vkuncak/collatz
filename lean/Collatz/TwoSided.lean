import Collatz.Compression

/-!
# Distinct parity factors on both sides of a low state

If two inputs share the same first $L$ parities then their difference
is divisible by $2^L$. Thus a length-$L$ parity word can occur at most
once among distinct inputs in an interval of $2^L$ consecutive integers.
Moreover, throughout their common choices the two inputs keep their
order. These facts control repeated blocks near a low point.

A factor of length L determines a state uniquely inside any interval
of 2^L consecutive integers. Bound the values on the left of a minimum
by going backwards and those on the right by going forwards.
-/

namespace Collatz.TwoSided

/-- Agreement of input parities for the next L steps. -/
def Agree (L x y : Nat) : Prop := ∀ i, i < L → walk i x % 2 = walk i y % 2

theorem stride {L x y : Nat} (h : Agree L x y) : 2^L ∣ y-x := by
  induction L generalizing x y with
  | zero => simp
  | succ L ih =>
    have bit : x%2 = y%2 := h 0 (by omega)
    have d := Nat.mul_dvd_mul_left 2 (ih (x := T x) (y := T y)
      (fun i hi => h (i+1) (by omega)))
    rw [← Nat.pow_succ'] at d
    by_cases e : x%2 = 0
    · rwa [show 2*(T y-T x) = y-x by unfold T; split <;> omega] at d
    · rw [show 2*(T y-T x) = 3*(y-x) by unfold T; split <;> omega] at d
      exact (Nat.Coprime.pow_left _ (show Nat.Coprime 2 3 by decide)).dvd_of_dvd_mul_left d

theorem interval {L x y m : Nat} (h : Agree L x y)
    (a : m ≤ x) (b : x < m+2^L) (c : m ≤ y) (d : y < m+2^L) : x = y := by
  rcases Nat.lt_trichotomy x y with lt | eq | gt
  · have := Nat.le_of_dvd (by omega) (stride h)
    omega
  · exact eq
  · have sym : Agree L y x := fun i hi => (h i hi).symm
    have := Nat.le_of_dvd (by omega) (stride sym)
    omega

/-- Each odd input on an arc to the minimum saves a factor of three. -/
theorem backward (t x : Nat) : 3^(oddCount t x)*x ≤ 2^t*walk t x := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have e : 3^(x%2)*x ≤ 2*T x := by
      by_cases even : x%2 = 0
      · rw [even,T,ite_eq_left even,Nat.pow_zero]; omega
      · rw [show x%2 = 1 by omega,T,ite_eq_right even,Nat.pow_one]; omega
    rw [oddCount,Nat.pow_add,Nat.pow_succ',show walk (t+1) x = walk t (T x) from rfl]
    calc
      _ = 3^(oddCount t (T x))*(3^(x%2)*x) := by ac_rfl
      _ ≤ 3^(oddCount t (T x))*(2*T x) := Nat.mul_le_mul_left _ e
      _ = 2*(3^(oddCount t (T x))*T x) := by ac_rfl
      _ ≤ 2*(2^t*walk t (T x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ac_rfl

/-- The shifted value grows by a factor at most 3/2 in one step. -/
theorem forward (t m : Nat) : 2^t*(walk t m+1) ≤ 3^t*(m+1) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have e : 2*(T (walk t m)+1) ≤ 3*(walk t m+1) := by unfold T; split <;> omega
    rw [Nat.pow_succ, Nat.pow_succ', show walk (t+1) m = T (walk t m) from orbit_succ T t m,
        Nat.mul_assoc, Nat.mul_assoc 3]
    exact Nat.le_trans (Nat.mul_le_mul_left _ e)
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 3 ih)

private theorem shorter {b t z q : Nat} (le : t ≤ b) (h : 3^b*z < 2^b*q) :
    3^t*z < 2^t*q := by
  induction le with
  | refl => exact h
  | @step j _ ih =>
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 2] at h
    exact ih (by omega)

private theorem inside {L x m a b i : Nat} (hit : walk a x = m)
    (past : 2^a*m < m+2^L) (future : 3^b*(m+1) < 2^b*(m+1+2^L))
    (le : i ≤ a+b) : walk i x < m+2^L := by
  rcases Nat.le_total i a with left | right
  · have h := backward (a-i) (walk i x)
    change _ ≤ 2^(a-i)*orbit T (a-i) (orbit T i x) at h
    rw [← orbit_add,Nat.add_sub_of_le left,show orbit T a x = m from hit] at h
    have z := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (n := 2) (by decide)
      (Nat.sub_le a i))
    have p : 0 < 3^(oddCount (a-i) (walk i x)) := Nat.pow_pos (by decide)
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ p) (Nat.lt_of_le_of_lt h
      (Nat.lt_of_le_of_lt z past))
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le right
    have h := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (forward t m)
      (shorter (t := t) (by omega) future))
    rw [show walk (a+t) x = walk t (walk a x) from orbit_add T a t x,hit]
    omega

/-- All starts in the indicated interval have distinct L-factors whenever
their states are distinct. Only the starts have to fit in that interval. -/
theorem two_sided {L x m a b : Nat} (hit : walk a x = m)
    (low : ∀ i, i ≤ a+b → m ≤ walk i x)
    (past : 2^a*m < m+2^L) (future : 3^b*(m+1) < 2^b*(m+1+2^L))
    {i j : Nat} (hi : i ≤ a+b) (hj : j ≤ a+b)
    (h : Agree L (walk i x) (walk j x)) : walk i x = walk j x :=
  interval h (low i hi) (inside hit past future hi) (low j hj) (inside hit past future hj)

/-- A copy starting at a larger value stays strictly above a smaller
copy. In particular the larger arc cannot contain a cycle minimum. -/
theorem ordered {L x y i : Nat} (h : Agree L x y) (lt : x < y) (le : i ≤ L) :
    walk i x < walk i y := by
  induction i with
  | zero => exact lt
  | succ i ih =>
    have prior := ih (by omega)
    have bit := h i le
    rw [show walk (i+1) x = T (walk i x) from orbit_succ T _ _,
        show walk (i+1) y = T (walk i y) from orbit_succ T _ _]
    unfold T
    rw [bit]
    split <;> omega

/-- Growth estimate counting just odd inputs on the path to a copy. -/
theorem odd_forward (t m : Nat) :
    2^(oddCount t m)*(walk t m+1) ≤ 3^(oddCount t m)*(m+1) := by
  induction t generalizing m with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [show walk (t+1) m = walk t (T m) from rfl, oddCount]
    by_cases e : m%2 = 0
    · rw [e,Nat.zero_add]
      exact Nat.le_trans (ih (T m)) (Nat.mul_le_mul_left _ (by rw [T,ite_eq_left e]; omega))
    · have shift : 2*(T m+1) = 3*(m+1) := by rw [T,ite_eq_right e]; omega
      rw [show m%2 = 1 by omega,Nat.add_comm 1,Nat.pow_succ',Nat.pow_succ,
          Nat.mul_assoc,Nat.mul_assoc (3^_)]
      have a := Nat.mul_le_mul_left 2 (ih (T m))
      rw [Nat.mul_left_comm 2 (3^_),shift] at a
      exact a

/-- The first larger copy must already have used this much odd growth. -/
theorem copy_cost {L x m t : Nat} (h : Agree L x (walk t m))
    (lo : m ≤ x) (lt : x < walk t m) :
    2^(oddCount t m)*(m+1+2^L) ≤ 3^(oddCount t m)*(m+1) := by
  have d := Nat.le_of_dvd (by omega) (stride h)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (odd_forward t m)

end Collatz.TwoSided
