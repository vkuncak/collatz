import CollatzAnalysis.Visits
import Collatz.ShortestFork

/-!
# The price of a second climb in logarithms

The elementary development produces parameters in an explicit interval.
Choosing its left endpoint equal to the interval length makes the
second climb logarithmic in the bit length. This file keeps track
of both logarithms and transfers the gain to fixed landing depths.

The lower bounds do not use the Subspace Theorem.
-/

namespace CollatzAnalysis

open Collatz Collatz.PeakTail Collatz.ShortestFork

/-- The base-two logarithm of the base-two logarithm. -/
noncomputable def ll (x : ℕ) : ℝ := Real.logb 2 (lg x)

theorem inS_large {x : ℕ} (hx : InS x) : 20 ≤ x := by unfold InS at hx; omega

theorem inS_pos {x : ℕ} (hx : InS x) : 0 < x := (by decide : 0 < 20).trans_le (inS_large hx)

theorem lg_ge_one {x : ℕ} (hx : 2 ≤ x) : 1 ≤ lg x := by
  have m := lg_le (by decide) hx
  rwa [lg_two] at m

theorem ll_nonneg {x : ℕ} (hx : 2 ≤ x) : 0 ≤ ll x :=
  Real.logb_nonneg (by norm_num) (lg_ge_one hx)

theorem lg_two_pow (r : ℕ) : lg (2^r) = (r:ℝ) := by rw [lg_pow,lg_two,mul_one]

theorem peak_upper (n : ℕ) : lg (peak n) ≤ (6:ℝ)*(n+1) := by
  have step : peak n ≤ 2^(6*(n+1)) := by
    rw [Nat.pow_mul]
    change peak n ≤ 64^(n+1)
    rw [Nat.pow_succ']
    have := peak_formula n
    omega
  have t := lg_le (inS_pos (peak_mem n)) step
  rw [lg_two_pow] at t
  exact_mod_cast t

theorem peak_lower (n : ℕ) : n ≤ peak n := by
  have h : n+1 ≤ 64^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have := peak_formula n
  omega

theorem peak_ll {r D n : ℕ} (size : n < 2^(r+D+1)) : ll (peak n) ≤ (r:ℝ)+D+4 := by
  have lgpos : 0 < lg (peak n) :=
    lt_of_lt_of_le (by norm_num) (lg_ge_one (le_trans (by decide) (inS_large (peak_mem n))))
  have hi : 6*(n+1) ≤ 2^(r+D+4) := by
    rw [show r+D+4 = r+D+1+3 by omega,pow_add 2 (r+D+1)]
    omega
  have bound : lg (peak n) ≤ (2:ℝ)^(r+D+4 : ℕ) :=
    (peak_upper n).trans (by exact_mod_cast hi)
  have h := (Real.logb_le_logb (b:=2) (by norm_num) lgpos (by positivity)).mpr bound
  rw [Real.logb_pow,show Real.logb 2 2 = 1 by simp] at h
  simpa [ll] using h

theorem scale_bound {r n x : ℕ} (hx : InS x)
    (gain : 3^(6*n+r) ≤ 2^r*(2304*(x+7))) :
    kappa * lg (peak n) + (kappa-1)*r ≤ lg x + 23 := by
  have hx' := inS_large hx
  have low : 3^(6*n+r) ≤ 2^r*(2^13*x) :=
    gain.trans (Nat.mul_le_mul_left _ (by omega))
  have p := inS_pos hx
  have comp := lg_le (by positivity) low
  rw [lg_pow,lg_mul (by positivity) (by positivity),lg_two_pow,
      lg_mul (by positivity) p,lg_two_pow] at comp
  change ((↑(6*n+r : ℕ)):ℝ)*kappa ≤ _ at comp
  push_cast at comp
  have upper := mul_le_mul_of_nonneg_left (peak_upper n)
    (show 0 ≤ kappa by linarith [kappa_bounds.1])
  linarith only [kappa_bounds.2,comp,upper]

/-- The constant is uniform in both the requested length r and the
choice of n inside the stated interval. D counts the extra bits. -/
theorem log_gain {r D n x : ℕ} (hx : InS x)
    (gain : 3^(6*n+r) ≤ 2^r*(2304*(x+7))) (size : n < 2^(r+D+1)) :
    kappa * lg (peak n) + (kappa-1)*ll (peak n) ≤ lg x + (D+27:ℝ) := by
  have s := scale_bound hx gain
  have b := mul_le_mul_of_nonneg_left (peak_ll size) (sub_nonneg.mpr kappa_bounds.1)
  have c := mul_le_mul_of_nonneg_right (show kappa-1 ≤ 1 by linarith [kappa_bounds.2])
    (show 0 ≤ (D:ℝ)+4 by positivity)
  linarith only [s,b,c]

theorem gain_landings (h : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ InS p ∧ InS (orbit landing (h+2) p) ∧
      kappa*lg p + (kappa-1)*ll p ≤ lg (orbit landing (h+2) p) + C := by
  let D := 3*h+2
  refine ⟨(D:ℝ)+27,?_⟩
  intro N
  let r := N+3
  obtain ⟨n,lo,hi,gain,mem⟩ := fixed_gain r h (2^(r+D)) (by unfold r; omega)
  have lower : N ≤ n := le_trans (le_trans (show N ≤ r+D by unfold r; omega)
    (Nat.lt_two_pow_self).le) lo
  have size : n < 2^(r+D+1) := by
    rw [pow_succ,mul_two]
    exact hi
  refine ⟨peak n,lower.trans (peak_lower n),peak_mem n,mem,log_gain mem ?_ size⟩
  exact gain.trans (Nat.mul_le_mul_left _ (by omega))

end CollatzAnalysis
