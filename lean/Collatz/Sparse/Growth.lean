import Collatz.Sparse.Basic
import Collatz.Sparse.Small

/-!
# Linear growth of the score along every orbit avoiding one

The ratio $317/200$ lies just above $\log_2 3$. On a path that never reaches
1, every value exceeds 16384, so the error from the added 1 fits inside this
small gap. Too few odd steps for too long would drive the path below that
threshold.

The resulting estimate (`Sparse.score_linear`) says that for every $t$ the
score $s$ from a positive start $x$ avoiding 1 satisfies

$$
194637s \ge 200t - 38927600(\lfloor\log_2 x\rfloor+1).
$$

Only the last term depends on the start. Thus the score eventually stays above
any fixed level. Combined with repeated visits to the six classes, this gives
arbitrarily late records.
-/

namespace Collatz.Sparse

set_option exponentiation.threshold 200000

private theorem attenuation :
    (49153 : Nat)^122800 ≤ 16384^122800 * 2^194637 := by
  decide +kernel

private theorem powered_step {x : Nat} (le : 16384 < x) :
    2^122800 * (T x)^122800 ≤ 2^(194637*(x%2)) * x^122800 := by
  by_cases even : x%2 = 0
  · have e : 2*T x = x := by rw [T,ite_eq_left even]; omega
    rw [← Nat.mul_pow,e,even,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_refl _
  · have e : 16384*(2*T x) ≤ 49153*x := by rw [T,ite_eq_right even]; omega
    have p := Nat.pow_le_pow_left e 122800
    rw [Nat.mul_pow, Nat.mul_pow 2, Nat.mul_pow 49153] at p
    rw [show x%2 = 1 by omega, Nat.mul_one]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 16384) (n := 122800) (by decide))
    apply Nat.le_trans p
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ attenuation

private theorem powered_walk {x t : Nat} (large : ∀ i, i < t → 16384 < walk i x) :
    2^(122800*t) * (walk t x)^122800 ≤ 2^(194637*oddCount t x) * x^122800 := by
  induction t generalizing x with
  | zero => simp [walk,orbit,oddCount]
  | succ t ih =>
    have le : 16384 < x := large 0 (Nat.succ_pos _)
    have next : ∀ i, i < t → 16384 < walk i (T x) :=
      fun i hi => large (i+1) (Nat.succ_lt_succ hi)
    have a := Nat.mul_le_mul_left (2^122800) (ih next)
    have b := Nat.mul_le_mul_left (2^(194637*oddCount t (T x))) (powered_step le)
    rw [Nat.mul_left_comm] at b
    have ab := Nat.le_trans a b
    rw [Nat.mul_left_comm (2^(194637*oddCount t (T x)))] at ab
    rw [Nat.mul_succ,Nat.pow_add,oddCount,Nat.mul_add,Nat.pow_add,walk,orbit]
    rw [Nat.mul_comm (2^(122800*t)),Nat.mul_assoc,Nat.mul_assoc]
    exact ab

/-- A finite segment needs only the lower bound on the inputs to its steps. -/
theorem score_slack_until {x t : Nat} (hx : 0 < x) (large : ∀ i, i < t → 16384 < walk i x) :
    (oddCount t x : Int) ≤ 614 * score x t + 122800 * ((Nat.log2 x : Int) + 1) := by
  have a := powered_walk large
  have b := Nat.le_mul_of_pos_right (2^(122800*t)) (Nat.pow_pos (walk_pos hx t) (n := 122800))
  have c := Nat.mul_le_mul_left (2^(194637*oddCount t x))
    (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := x))) 122800)
  have l := Nat.le_trans b (Nat.le_trans a c)
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at l
  unfold score
  omega

/-- On any orbit avoiding one, 614 times the score gains at least
one bit per odd input, up to a fixed cost for the starting value. -/
theorem score_slack {x : Nat} (hx : 0 < x) (hn : ¬ Reaches T x 1) (t : Nat) :
    (oddCount t x : Int) ≤ 614 * score x t + 122800 * ((Nat.log2 x : Int) + 1) := by
  apply score_slack_until hx
  intro i _
  exact Nat.lt_of_not_le fun h =>
    hn (Reaches.trans ⟨i,rfl⟩ (small_reaches (walk_pos hx i) h))

/-- A lower bound linear in the number of shortcut steps, with a
logarithmic cost for the starting value. -/
theorem score_linear {x : Nat} (hx : 0 < x) (hn : ¬ Reaches T x 1) (t : Nat) :
    200 * (t : Int) ≤ 194637 * score x t + 38927600 * ((Nat.log2 x : Int) + 1) := by
  have h := score_slack hx hn t
  unfold score at *
  omega

theorem score_threshold {x : Nat} (hx : 0 < x) (hn : ¬ Reaches T x 1) (m t : Nat)
    (ht : 974*m + 194638*(Nat.log2 x + 1) ≤ t) : (m : Int) ≤ score x t := by
  have h := score_linear hx hn t
  omega

theorem score_large {x : Nat} (hx : 0 < x) (hn : ¬ Reaches T x 1) (m : Nat) :
    ∃ n, ∀ t, n ≤ t → (m : Int) ≤ score x t :=
  ⟨_,score_threshold hx hn m⟩

/-- The same threshold works without assuming nonconvergence if the
orbit is given enough additional steps to finish from a small input. -/
theorem score_or_hit {x : Nat} (hx : 0 < x) (m t : Nat)
    (ht : 974*m + 194638*(Nat.log2 x + 1) ≤ t) :
    (m : Int) ≤ score x t ∨ ∃ i, i ≤ t + 105*16384 ∧ walk i x = 1 := by
  by_cases small : ∃ i, i < t ∧ walk i x ≤ 16384
  · obtain ⟨i,hi,le⟩ := small
    obtain ⟨j,hj,e⟩ := small_reaches_bound (walk_pos hx i) le
    exact .inr ⟨i+j,by omega,by rw [walk,orbit_add]; exact e⟩
  · have large : ∀ i, i < t → 16384 < walk i x :=
      fun i hi => Nat.lt_of_not_le fun le => small ⟨i,hi,le⟩
    have h := score_slack_until hx large
    left
    unfold score at *
    omega

end Collatz.Sparse
