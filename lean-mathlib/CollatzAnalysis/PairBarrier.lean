import CollatzAnalysis.PairPrices

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real

/-!
# A strictly decreasing weighted average

A large normalized offset $x$ suggests the weight
$H=(R/|x|)^t$. Cap it at one. At a small offset the
matching branches could then have total weight one.
Decrease $H$ by a fraction proportional to the mark.
This turns the eventual loss on prescribed matching
steps into a strict inequality at **every** step.
-/

variable {z : ℝ}

def outer (P : Prices z) (x : ℝ) := (P.R/max P.R |x|)^P.t
def signal (P : Prices z) (x d : ℝ) := mark P.R (rebate z) P.L x d
def shield (P : Prices z) (x d : ℝ) := outer P x*(1-P.ε*signal P x d)
def speed (P : Prices z) := 1-P.ε*rebate z^P.L

theorem outer_small (P : Prices z) {x : ℝ} (h : |x|≤P.R) : outer P x=1 := by
  rw [outer,max_eq_left h,div_self P.size.ne',one_rpow]

theorem outer_range (P : Prices z) (x : ℝ) : 0<outer P x ∧ outer P x≤1 := by
  have u := P.size
  have a := u.trans_le (le_max_left P.R |x|)
  exact ⟨rpow_pos_of_pos (div_pos u a) _,rpow_le_one (div_pos u a).le
    ((div_le_iff₀ a).mpr (by simp)) P.power.le⟩

theorem signal_range (P : Prices z) (x d : ℝ) : 0≤signal P x d ∧ signal P x d≤1 :=
  mark_range (rebate_range P.bias).1.le (rebate_range P.bias).2.1 _ _ _

theorem shield_range (P : Prices z) (x d : ℝ) :
    (1-P.ε)*outer P x≤shield P x d ∧ shield P x d≤outer P x ∧
      shield P x d≤1-P.ε*signal P x d := by
  have a := P.loss
  have b := P.half
  have ⟨c,e⟩ := signal_range P x d
  have ⟨f,g⟩ := outer_range P x
  have i : 1-P.ε≤1-P.ε*signal P x d := by nlinarith
  rw [shield]
  exact ⟨by rw [mul_comm];exact mul_le_mul_of_nonneg_left i f.le,
    mul_le_of_le_one_right f.le (by nlinarith),
    mul_le_of_le_one_left (by linarith) g⟩

theorem shield_pos (P : Prices z) (x d : ℝ) : 0<shield P x d :=
  lt_of_lt_of_le (mul_pos (by linarith [P.half]) (outer_range P x).1)
    (shield_range P x d).1

theorem speed_range (P : Prices z) : 0<speed P ∧ speed P<1 ∧ 1-P.ε≤speed P := by
  have ⟨a,b,_⟩ := rebate_range P.bias
  have c := mul_le_of_le_one_right P.loss.le (pow_le_one₀ a.le b (n:=P.L))
  have d := mul_pos P.loss (pow_pos a P.L)
  unfold speed
  exact ⟨by linarith [P.half],by linarith,by linarith⟩

theorem shield_pay (P : Prices z) (x d : ℝ) :
    (1-2*P.ε)*outer P x≤speed P*shield P x d := by
  calc
    _ ≤ ((1-P.ε)*(1-P.ε))*outer P x :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg P.ε]) (outer_range P x).1.le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul (speed_range P).2.2 (shield_range P x d).1
        (mul_nonneg (by linarith [P.half]) (outer_range P x).1.le) (speed_range P).1.le

theorem large_shift (P : Prices z) {x y h : ℝ}
    (big : P.R≤|x|) (pos : 0<h) (step : |x|≤h*|y|) (d : ℝ) :
    shield P y d ≤ h^P.t * outer P x := by
  refine (shield_range P y d).2.1.trans ?_
  have a := P.size
  have b := a.trans_le (le_max_left P.R |y|)
  have c := a.trans_le big
  rw [outer,outer,max_eq_right big,← mul_rpow pos.le (div_pos a c).le]
  refine rpow_le_rpow (div_pos a b).le ?_ P.power.le
  rw [← mul_div_assoc,div_le_div_iff₀ b c]
  have w := step.trans (mul_le_mul_of_nonneg_left (le_max_right P.R |y|) pos.le)
  exact (mul_le_mul_of_nonneg_left w a.le).trans_eq (by ring)

theorem shift_cost (P : Prices z) {x y : ℝ} (h : |x|≤2*|y|+1) (d : ℝ) :
    shield P y d ≤ (2*P.k)^P.t*outer P x := by
  by_cases big : P.R≤|x|
  · refine large_shift P big (by linarith [P.margin]) ?_ d
    apply (P.high _ big).trans
    nlinarith [mul_le_mul_of_nonneg_left (show |x|-1≤2*|y| by linarith)
      (show 0≤P.k by linarith [P.margin])]
  rw [outer_small P (le_of_not_ge big),mul_one]
  exact (shield_range P y d).2.1.trans ((outer_range P y).2.trans
    (one_le_rpow (by linarith [P.margin]) P.power.le))

theorem pay_mismatch (P : Prices z) (x d : ℝ) :
    2*crossChance z*((2*P.k)^P.t*outer P x) ≤ speed P*shield P x d := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right P.differ (outer_range P x).1.le).trans
    (shield_pay P x d)

theorem pay_high (P : Prices z) {x d : ℝ} (big : P.R≤|x|) (ld : |d|≤1) :
    fallChance z*shield P (x/2) d + riseChance z*shield P ((3*x+d)/2) d ≤
      speed P*shield P x d := by
  have hz : 0<z := by linarith [P.bias]
  have f := shift_cost P (x:=x) (y:=x/2)
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith) d
  have b : 3*|x|≤2*|(3*x+d)/2|+1 := by
    have a := abs_add_le (3*x+d) (-d)
    rw [show 3*x+d+ -d=3*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_neg] at a
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have g : |x|≤2*P.k/3*|(3*x+d)/2| := by
    apply (P.high _ big).trans
    nlinarith [mul_le_mul_of_nonneg_left (show |x|-1≤2/3*|(3*x+d)/2| by linarith)
      (show 0≤P.k by linarith [P.margin])]
  have t := large_shift P big (by linarith [P.margin]) g d
  refine (add_le_add (mul_le_mul_of_nonneg_left f (by unfold fallChance;positivity))
    (mul_le_mul_of_nonneg_left t (by unfold riseChance;positivity))).trans ?_
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact (mul_le_mul_of_nonneg_right P.agree (outer_range P x).1.le).trans
    (shield_pay P x d)

theorem signal_mean (P : Prices z) {x : ℝ} (h : |x|<P.R) (d : ℝ) :
    2*signal P x d ≤ fallChance z*signal P (x/2) d +
      riseChance z*signal P ((3*x+d)/2) d := by
  obtain ⟨g,_,a,b⟩ := rebate_range P.bias
  have t : signal P x d ≤ rebate z * max (signal P (x/2) d)
      (signal P ((3*x+d)/2) d) := mark_low g.le h
  have c := (signal_range P (x/2) d).1
  have e := (signal_range P ((3*x+d)/2) d).1
  rw [mul_max_of_nonneg _ _ g.le] at t
  rcases le_max_iff.mp t with t|t
  · nlinarith [mul_le_mul_of_nonneg_right a c,
      mul_nonneg (show 0≤riseChance z by linarith) e]
  nlinarith [mul_le_mul_of_nonneg_right b e,
    mul_nonneg (show 0≤fallChance z by linarith) c]

theorem pay_match (P : Prices z) {x d : ℝ} (ld : |d|≤1)
    (valid : 1/2≤|d| ∨ (d=0 ∧ 1/2≤|x|)) :
    fallChance z*shield P (x/2) d + riseChance z*shield P ((3*x+d)/2) d ≤
      speed P*shield P x d := by
  rcases le_or_gt P.R |x| with big|small
  · exact pay_high P big ld
  have hz : 0<z := by linarith [P.bias]
  have a := (shield_range P (x/2) d).2.2
  have b := (shield_range P ((3*x+d)/2) d).2.2
  have c : fallChance z+riseChance z=1 := by
    rw [fallChance,riseChance,← add_div,div_self (by positivity)]
  have h : rebate z^P.L≤signal P x d := P.force x d ld valid
  refine (add_le_add (mul_le_mul_of_nonneg_left a (by unfold fallChance;positivity))
    (mul_le_mul_of_nonneg_left b (by unfold riseChance;positivity))).trans ?_
  calc
    _ ≤ 1-2*P.ε*signal P x d := by
      linarith [mul_le_mul_of_nonneg_left (signal_mean P small d) P.loss.le]
    _ ≤ (1-P.ε*signal P x d)^2 := by nlinarith [sq_nonneg (P.ε*signal P x d)]
    _ ≤ _ := by
      have r : shield P x d = 1-P.ε*signal P x d := by
        rw [shield,outer_small P small.le,one_mul]
      rw [pow_two,← r]
      exact mul_le_mul_of_nonneg_right
        (by rw [r,speed];nlinarith [mul_le_mul_of_nonneg_left h P.loss.le])
        (shield_pos ..).le

end

end CollatzAnalysis.Survival
