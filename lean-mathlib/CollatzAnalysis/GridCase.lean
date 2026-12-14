import CollatzAnalysis.GridSum

/-!
# The first ratio in the list of exceptional counts

At $p/q=114208327604/72057431991$, the balanced-word estimate
restricts a hypothetical minimum to less than $1.332\cdot2^{71}$.
The distinction from the earlier upper bound of $1.621\cdot2^{71}$
is useful because this crosses the threshold $4\cdot 2^{71}/3$.

We retain a few more digits of $\log 2$ than the general Farey
checker. All comparison constants below are rational numbers.
-/

namespace CollatzAnalysis.Grid

open Real Collatz FloorRank Gelfond Enclosure

theorem logGap {p q D : ℕ} (po : 0<q) (pd : 0<D)
    (bound : (1:ℚ)/D < ((p:ℚ)-q*deltaHi215)*(6931471803/10000000000)) :
    1/(D:ℝ)<Lam p q := by
  have h : (1:ℝ)/D < ((p:ℝ)-q*(deltaHi215:ℝ))*(6931471803/10000000000) := by
    have b : (((1:ℚ)/D:ℚ):ℝ) < ((((p:ℚ)-q*deltaHi215)*(6931471803/10000000000):ℚ):ℝ) := by
      exact_mod_cast bound
    push_cast at b
    exact b
  have u := logb_lt_deltaHi215
  rw [← log_div_log,div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))] at u
  have dp : 0<(1:ℝ)/D := by positivity
  have qp : 0<(q:ℝ) := by positivity
  have pos : 0 < (p:ℝ)-q*(deltaHi215:ℝ) := by linarith only [dp,h]
  unfold Lam
  linarith only [h,mul_lt_mul_of_pos_left log_two_gt_d9 pos,mul_lt_mul_of_pos_left u qp]

namespace First

abbrev steps : ℕ := 114208327604
abbrev odds : ℕ := 72057431991
abbrev D : ℕ := 181458890200

theorem cop : steps.Coprime odds := by decide +kernel

theorem gap : 1/(D:ℝ) < Lam steps odds :=
  logGap (by decide) (by decide) (by decide +kernel)

theorem cap {x d : ℕ} (c : MinCycle x (steps*d))
    (o : oddCount (steps*d) x=odds*d) :
    x < 3143983945393218516874 := by
  have k := price c o cop (by decide) (by norm_num [D]) gap
  have h : (x:ℝ)<3143983945393218516874 := by
    by_contra! high
    have z : 0 < 6*(x:ℝ)-(D+1) := by
      by_contra! h
      unfold D at h
      push_cast at h
      linarith only [h,high]
    unfold odds D at k z
    push_cast at k z
    linarith only [high,k,mul_lt_mul_of_pos_left log_two_gt_d9 z]
  exact_mod_cast h

/-- An upper bound on a hypothetical minimum rules out a whole
ray of count pairs, including the first pair and twice that pair
in the earlier list. -/
theorem beyond {x P : ℕ} (c : MinCycle x P) (big : 3143983945393218516874≤x) :
    (P=217976794617 ∧ oddCount P x=137528045312) ∨
      (332185122221≤P ∧ 209585477303≤oddCount P x) := by
  have exc (d : ℕ) (e : P=steps*d) (h : oddCount P x=odds*d) : False := by
    subst P
    exact (Nat.not_lt_of_ge big) (cap c h)
  rcases CyclePair.counts c (by omega) with ⟨e,h⟩|r|⟨e,h⟩|r
  · exact (exc 1 e h).elim
  · exact .inl r
  · exact (exc 2 e h).elim
  · exact .inr r

end First

end CollatzAnalysis.Grid
