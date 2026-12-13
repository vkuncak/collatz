import Collatz.Nine
import Collatz.Record

/-!
# Sharp contraction for first positive parity records

The record index increases exactly when $n$ is even or
$n\equiv7\pmod8$. The former makes $9n-1$ odd and gives an immediate
record. The latter gives the word 011 just seen. All other positive
indices contract to at most $6n/7$. Equality in this last ratio occurs
at 21. Keeping the exceptional branches visible is essential when
trying to iterate the estimate.

Each nonterminal record has one more odd step than even steps. If an
even input on a successful path is a unit modulo 3, it must be at least
10. This gives a uniform product estimate for the long branches.
-/

namespace Collatz.Record

private theorem odds_le (t x : Nat) : oddCount t x ≤ t := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [oddCount]
    have := ih (T x)
    omega

private theorem no_return {x : Nat} (h : x = 1 ∨ x = 2 ∨ x = 4) (t : Nat) :
    walk t x % 9 ≠ 8 := by
  induction t generalizing x with
  | zero =>
    change x%9 ≠ 8
    omega
  | succ t ih =>
    apply ih (x := T x)
    rcases h with rfl | rfl | rfl <;> decide

private theorem even_factor {x t : Nat} (unit : x%3 ≠ 0)
    (endpt : walk (t+1) x % 9 = 8) (he : x%2 = 0) :
    11*(T x+1) ≤ 6*(x+1) := by
  have small : ¬ (T x = 1 ∨ T x = 2 ∨ T x = 4) :=
    fun h => no_return h t endpt
  rw [T,ite_eq_left he] at small ⊢
  omega

/-- This estimate applies to any segment from a unit to the section,
even if it crosses that section or sets a parity record along the way. -/
theorem unit_bound {x t : Nat} (unit : x%3 ≠ 0) (endpt : walk t x % 9 = 8) :
    4^(oddCount t x) * 11^(t - oddCount t x) * (walk t x+1) ≤ 6^t * (x+1) := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have next : T x%3 ≠ 0 := by unfold T; split <;> omega
    have b := ih next endpt
    let d := 4^(oddCount t (T x)) * 11^(t - oddCount t (T x))
    have aux (w : Nat) (h : w * (T x+1) ≤ 6*(x+1)) :
        (d*w) * (walk t (T x)+1) ≤ 6^(t+1) * (x+1) := by
      calc
        _ = d * (walk t (T x)+1) * w := by ac_rfl
        _ ≤ 6^t * (T x+1) * w := Nat.mul_le_mul_right _ b
        _ = 6^t * (w * (T x+1)) := by ac_rfl
        _ ≤ 6^t * (6*(x+1)) := Nat.mul_le_mul_left _ h
        _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
    have le := odds_le t (T x)
    rw [oddCount]
    by_cases he : x%2 = 0
    · rw [he,Nat.zero_add,show t+1-oddCount t (T x) = t-oddCount t (T x)+1 by omega,
        Nat.pow_succ,← Nat.mul_assoc]
      exact aux 11 (even_factor unit endpt he)
    · rw [show x%2=1 by omega,Nat.add_comm 1 _,Nat.succ_sub_succ,Nat.pow_succ,
        Nat.mul_right_comm _ 4 _]
      exact aux 4 (by rw [T,ite_eq_right he]; omega)

private theorem power_ratio {k : Nat} (h : 3 ≤ k) :
    32 * 6^(2*k+1) ≤ 27 * (4^(k+1) * 11^k) := by
  induction h with
  | refl => decide
  | @step k _ ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,Nat.pow_add,Nat.pow_succ 4 (k+1),Nat.pow_succ 11 k]
    rw [Nat.mul_mul_mul_comm (4^(k+1))]
    omega

theorem long_bound {x k : Nat} (unit : x%3 ≠ 0) (endpt : walk (2*k+1) x % 9 = 8)
    (num : oddCount (2*k+1) x = k+1) (long : 3 ≤ k) :
    32 * (walk (2*k+1) x+1) ≤ 27 * (x+1) := by
  have b := unit_bound unit endpt
  rw [num,show 2*k+1-(k+1) = k by omega] at b
  have pos : 0 < 4^(k+1)*11^k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = 32 * (4^(k+1) * 11^k * (walk (2*k+1) x+1)) := by ac_rfl
    _ ≤ 32 * (6^(2*k+1) * (x+1)) := Nat.mul_le_mul_left _ b
    _ = 32 * 6^(2*k+1) * (x+1) := by rw [Nat.mul_assoc]
    _ ≤ 27 * (4^(k+1) * 11^k) * (x+1) := Nat.mul_le_mul_right _ (power_ratio long)
    _ = _ := by ac_rfl

/-- The largest endpoint at fixed starting value and parity counts
would result from placing every even step before every odd step. -/
theorem affine_bound (x t : Nat) :
    2^t * (walk t x+1) ≤ 3^(oddCount t x) * (x + 2^(t - oddCount t x)) := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have b := Nat.mul_le_mul_left 2 (ih (T x))
    rw [← Nat.mul_assoc,Nat.mul_comm 2 (2^t),← Nat.pow_succ,
        Nat.mul_left_comm 2] at b
    rw [oddCount]
    refine Nat.le_trans b ?_
    by_cases he : x%2 = 0
    · have le := odds_le t (T x)
      rw [he,Nat.zero_add,show t+1-oddCount t (T x) = t-oddCount t (T x)+1 by omega,Nat.pow_succ]
      apply Nat.mul_le_mul_left
      have next : T x*2=x := by rw [T,ite_eq_left he]; omega
      omega
    · rw [show x%2=1 by omega,Nat.add_comm 1 _,Nat.succ_sub_succ,Nat.pow_succ,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have pos : 0 < 2^(t-oddCount t (T x)) := Nat.pow_pos (by decide)
      have next : 2*T x = 3*x+1 := by rw [T,ite_eq_right he]; omega
      omega

private theorem short_excluded {x n : Nat} (start : x+1 = 9*n) (odd : n%2 = 1)
    (other : n%8 ≠ 7) : oddCount 3 x ≤ 1 := by
  simp only [oddCount,Nat.add_zero]
  have ex : x%2 = 0 := by omega
  rw [T,ite_eq_left ex,T]
  split <;> omega

private theorem discrete {n m : Nat} (hn : 1 < n) (odd : n%2 = 1) (b : 32*m ≤ 27*n+9) :
    7*m ≤ 6*n := by
  apply Nat.le_of_not_lt
  intro bad
  have eq : 7*m = 6*n+1 := by omega
  have small : n ≤ 10 := by omega
  have res : n = 1 + 7*(n-m) := by omega
  omega

/-- The first-record condition on proper prefixes is not needed. Any
path between section points with one extra odd step obeys these bounds
outside the two growing residue classes. -/
theorem excess_bound {x n t : Nat} (start : x+1 = 9*n) (odd : n%2 = 1)
    (other : n%8 ≠ 7) (endpt : walk t x%9 = 8) (balance : 2*oddCount t x = t+1) :
    32 * Nine.index (walk t x) ≤ 27*n+9 ∧ 7 * Nine.index (walk t x) ≤ 6*n := by
  obtain ⟨k,rfl,num⟩ : ∃ k, t = 2*k+1 ∧ oddCount t x = k+1 :=
    ⟨oddCount t x - 1,by omega,by omega⟩
  have hn : 1 < n := by
    by_cases small : n ≤ 1
    · have eq : T x = 4 := by unfold T; split <;> omega
      exact (no_return (x := T x) (.inr (.inr eq)) (2*k) endpt).elim
    · omega
  suffices b : 32 * Nine.index (walk (2*k+1) x) ≤ 27*n+9 from ⟨b,discrete hn odd b⟩
  unfold Nine.index
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | long
  · change oddCount 1 x = 1 at num
    simp only [oddCount] at num
    omega
  · have := short_excluded start odd other
    change oddCount 3 x = 2 at num
    omega
  · have b := affine_bound x (2*2+1)
    rw [num] at b
    change 32 * (walk (2*2+1) x+1) ≤ 27 * (x+4) at b
    omega
  · have := long_bound (by omega) endpt num long
    omega

theorem sharp_contraction {x n : Nat} (start : x+1 = 9*n) (odd : n%2 = 1)
    (other : n%8 ≠ 7) :
    32 * Nine.index (landing x) ≤ 27*n+9 ∧ 7 * Nine.index (landing x) ≤ 6*n := by
  obtain ⟨_,stop,endpt,_⟩ := spec (x := x) (by omega)
  rcases stop with term | res
  · rw [term,show Nine.index 1 = 0 from rfl]
    omega
  · have := endpt (by omega)
    unfold excess at this
    exact excess_bound start odd other res (by omega)

/-- A record witness before visiting 1 forces an actual record
no later, and rules out a terminal 1 at that earlier stop. -/
private theorem witness {x t : Nat} (hx : x%9 = 8)
    (endpt : walk t x%9 = 8) (balance : 2*oddCount t x = t+1) :
    0 < gap x ∧ gap x ≤ t ∧ 2*oddCount (gap x) x = gap x+1 := by
  have le := gap_le (x := x) (i := t) (.inr (by unfold excess; omega))
  have ne : landing x ≠ 1 := by
    intro term
    have bad := no_return (.inl term) (t-gap x)
    change orbit T (t-gap x) (orbit T (gap x) x)%9 ≠ 8 at bad
    rw [← orbit_add,Nat.add_sub_of_le le] at bad
    exact bad endpt
  obtain ⟨pos,_,last,_⟩ := spec hx
  specialize last ne
  unfold excess at last
  exact ⟨pos,le,by omega⟩

theorem even {x n : Nat} (start : x+1 = 9*n) (he : n%2 = 0) :
    gap x = 1 ∧ landing x+1 = 9*(3*n/2) := by
  have e : T x+1 = 9*(3*n/2) := by rw [T,ite_eq_right (by omega)]; omega
  obtain ⟨pos,le,_⟩ := witness (x := x) (t := 1) (by omega)
    (show T x%9 = 8 by omega) (by simp only [oddCount]; omega)
  have g : gap x = 1 := by omega
  exact ⟨g,by rw [landing,g]; exact e⟩

theorem word011 {x n q : Nat} (start : x+1 = 9*n) (hq : n+1 = 8*q) :
    gap x = 3 ∧ landing x+1 = 9*(9*q-1) := by
  have e1 : T x = 36*q-5 := by rw [T,ite_eq_left (by omega)]; omega
  have e2 : T (T x) = 54*q-7 := by rw [T,ite_eq_right (by omega)]; omega
  have e3 : T (T (T x))+1 = 9*(9*q-1) := by rw [T,ite_eq_right (by omega)]; omega
  obtain ⟨pos,le,count⟩ := witness (x := x) (t := 3) (by omega)
    (show T (T (T x))%9 = 8 by omega) (by simp only [oddCount]; omega)
  have g : gap x = 3 := by
    by_cases first : gap x = 1
    · rw [first] at count
      simp only [oddCount] at count
      omega
    · omega
  exact ⟨g,by rw [landing,g]; exact e3⟩

/-- Equality in the affine bound holds on this entire progression.
The third step visits the section, but only the fifth sets a record. -/
theorem word00111 {x n : Nat} (start : x+1 = 9*n) (r : n%32 = 21) :
    gap x = 5 ∧ 32 * Nine.index (landing x) = 27*n+9 := by
  have e1 : T x = x/2 := by rw [T,ite_eq_left (by omega)]
  have e2 : T (T x) = (9*n-1)/4 := by rw [T,ite_eq_left (by omega)]; omega
  have e3 : T (T (T x)) = (27*n+1)/8 := by rw [T,ite_eq_right (by omega)]; omega
  have e4 : T (T (T (T x))) = (81*n+11)/16 := by rw [T,ite_eq_right (by omega)]; omega
  have e5 : T (T (T (T (T x)))) = (243*n+49)/32 := by rw [T,ite_eq_right (by omega)]; omega
  obtain ⟨pos,le,count⟩ := witness (x := x) (t := 5) (by omega)
    (show T (T (T (T (T x))))%9 = 8 by omega) (by simp only [oddCount]; omega)
  have g : gap x = 5 := by
    by_cases first : gap x = 1
    · rw [first] at count
      simp only [oddCount] at count
      omega
    by_cases second : gap x = 3
    · rw [second] at count
      have := short_excluded start (by omega) (by omega)
      omega
    omega
  refine ⟨g,?_⟩
  rw [landing,g,Nine.index]
  change 32 * ((T (T (T (T (T x)))) + 1) / 9) = _
  omega

theorem step_even {n : Nat} (he : n%2 = 0) : step n = 3*n/2 := by
  by_cases z : n = 0
  · rw [z,step_zero]
  have e := (even (Nine.point_eq (by omega)) he).2
  rw [step,Nine.index]
  omega

theorem step_011 {n q : Nat} (hq : n+1 = 8*q) : step n = 9*q-1 := by
  have e := (word011 (Nine.point_eq (by omega)) hq).2
  rw [step,Nine.index]
  omega

theorem step_contracts {n : Nat} (odd : n%2 = 1) (other : n%8 ≠ 7) :
    32 * step n ≤ 27*n+9 ∧ 7 * step n ≤ 6*n ∧ step n < n := by
  obtain ⟨a,b⟩ := sharp_contraction (Nine.point_eq (by omega)) odd other
  exact ⟨a,b,by unfold step; omega⟩

theorem step_growth_iff {n : Nat} (hn : 0 < n) :
    n < step n ↔ n%2 = 0 ∨ n%8 = 7 := by
  by_cases he : n%2 = 0
  · rw [step_even he]
    omega
  by_cases hb : n%8 = 7
  · rw [step_011 (q := (n+1)/8) (by omega)]
    omega
  · have := (step_contracts (n := n) (by omega) hb).2.2
    omega

theorem step_sharp_iff (n : Nat) : 32 * step n = 27*n+9 ↔ n%32 = 21 := by
  constructor
  · intro eq
    omega
  · intro r
    exact (word00111 (Nine.point_eq (by omega)) r).2

/-- At n = 21 both contraction bounds hold with equality, with output
18. It is the unique positive index attaining the factor 6/7. -/
theorem ratio_sharp_iff {n : Nat} (hn : 0 < n) : 7 * step n = 6*n ↔ n = 21 := by
  constructor
  · intro e
    have nongrowth : ¬ (n%2 = 0 ∨ n%8 = 7) := fun h =>
      (Nat.not_lt_of_ge (show step n ≤ n by omega)) ((step_growth_iff hn).mpr h)
    have := (step_contracts (n := n) (by omega) (by omega)).1
    have small : n ≤ 21 := by omega
    have mul : n = 7*(n-step n) := by omega
    omega
  · rintro rfl
    have := (step_sharp_iff 21).mpr (by decide)
    omega

end Collatz.Record
