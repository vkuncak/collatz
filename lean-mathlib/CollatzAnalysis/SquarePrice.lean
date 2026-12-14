import CollatzAnalysis.PairMass

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real

/-!
# One explicit choice at odds nine to one

These constants permit a direct check of every strict inequality.
The resulting exponential estimate is intended to prove
effectivity. It is very weak for numerical evaluation.
-/

theorem square_slope :
    matchCost 9 (1/2) (21/20)≤1-2*(1/20) ∧
    crossCost 9 (1/2) (21/20)≤1-2*(1/20) := by
  have a : √(2*(21/20))≤145/100 := by rw [sqrt_le_iff];norm_num
  have b : √(2*(21/20)/3)≤837/1000 := by rw [sqrt_le_iff];norm_num
  have c : √(9:ℝ)=3 := by rw [show (9:ℝ)=3^2 by norm_num,sqrt_sq (by norm_num)]
  unfold matchCost fallChance riseChance crossCost crossChance
  rw [← sqrt_eq_rpow,← sqrt_eq_rpow,c]
  constructor <;> linarith

def squarePrice : Prices 9 where
  t := 1/2
  k := 21/20
  R := 21
  ε := 1/20
  L := 19
  bias := by norm_num
  power := by norm_num
  margin := by norm_num
  size := by norm_num
  loss := by norm_num
  half := by norm_num
  high := by intros;linarith
  agree := square_slope.1
  differ := square_slope.2
  force := by
    intro x d ld v
    have a := rebate_range (by norm_num : (1:ℝ)<9)
    rcases le_or_gt 21 |x| with big|small
    · rw [mark_high big]
      exact pow_le_one₀ a.1.le a.2.1
    rcases v with u|⟨rfl,b⟩
    · exact mark_down a.1.le a.2.1 u ld (k:=12) (by norm_num) 7 (by norm_num;linarith)
    exact mark_up a.1.le a.2.1 ld 19 (by norm_num;linarith)

theorem square_speed : speed squarePrice = 1-(1/20:ℝ)^20 := by
  rw [speed,show squarePrice.ε=1/20 by rfl,show squarePrice.L=19 by rfl,
    pow_succ' (1/20:ℝ) 19]
  norm_num [rebate,fallChance]

theorem square_meeting (n : ℕ) (s : PairData) :
    joint 9 n s ≤ 2*(1-(1/20:ℝ)^20)^n := by
  rw [← square_speed]
  refine (joint_decay squarePrice n s).trans ?_
  have h := (speed_range squarePrice).1
  exact mul_le_of_le_one_right (by positivity)
    ((shield_range squarePrice _ _).2.1.trans (outer_range ..).2)

end

end CollatzAnalysis.Survival
