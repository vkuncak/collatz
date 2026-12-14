import CollatzAnalysis.WinningSlope

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# A bounded version of the score

Replace $x=1+S$ by $f_r(x)=(1-e^{-rx})/r$ with $r>0$.
For $x\ge0$ the new amount lies between zero and $x$.
Consequently the cost of rejecting any child is bounded
by the cost we already counted in the first moment.
The new amount is also bounded above by $1/r$.
-/

def truncExp (r x : ℝ) := (1-exp (-r*x))/r

def discounted (r : ℝ) (w : Word) := truncExp r (1+score w)
def keptCredit (r : ℝ) (w : Word) := flag Live w*discounted r w
def retained (z r : ℝ) (n : ℕ) :=
  ∑ w ∈ pool Live n, wt z w*discounted r w

variable {z r x : ℝ}

theorem trunc_bounds (hr : 0<r) (hx : 0≤x) :
    0≤truncExp r x ∧ truncExp r x ≤ x := by
  rw [truncExp]
  exact ⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) hr.le,
    (div_le_iff₀ hr).mpr (by linarith [add_one_le_exp (-r*x)])⟩

theorem trunc_limit (x : ℝ) :
    Tendsto (fun r => truncExp r x) (𝓝[>] 0) (𝓝 x) := by
  have d : HasDerivAt (fun r : ℝ => 1-exp (-r*x)) x 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).neg.mul_const x).exp).const_sub (1:ℝ))
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp d).mono_left (nhdsGT_le_nhdsNE 0)
  simpa [truncExp,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

theorem retained_limit (z : ℝ) (n : ℕ) :
    Tendsto (fun r => retained z r n) (𝓝[>] 0) (𝓝 (capital z n)) :=
  tendsto_finsetSum _ fun w _ => (trunc_limit (1+score w)).const_mul (wt z w)

theorem retained_mean (hz : 0<z) (r : ℝ) (n : ℕ) :
    retained z r n=(draw hz n).mean (keptCredit r) := by
  rw [retained,pool,sum_filter,Law.mean]
  apply sum_congr rfl
  intro w h
  change (if Live w then wt z w*discounted r w else 0) = (draw hz n).mass w*keptCredit r w
  simp only [wt,draw,mem_words.mp h,keptCredit,flag]
  split <;> ring

theorem retained_bounds (hz : 0<z) (hr : 0<r) (n : ℕ) :
    0≤retained z r n ∧ retained z r n≤1/r := by
  rw [retained_mean hz]
  constructor
  · apply Law.ge
    intro w _
    rw [keptCredit,flag]
    split
    · next h => rw [one_mul];exact (trunc_bounds hr (by linarith [score_nonneg h.ballot] : 0≤1+score w)).1
    rw [zero_mul]
  apply Law.le
  intro w _
  rw [keptCredit,flag,discounted,truncExp]
  split
  · rw [one_mul]
    exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) hr.le
  rw [zero_mul];positivity

theorem child_cost (hr : 0<r) (w : Word) (i : Bool) :
    let u := [i]
    let cost := flag Live w*discounted r (w++u)-keptCredit r (w++u)
    0≤cost ∧ cost≤credit Live w+flag Live w*score u-credit Live (w++u) := by
  dsimp only
  rw [keptCredit,credit,credit]
  by_cases b : Live (w++[i])
  · simp only [flag,b,b.prefix,ite_true,one_mul,sub_self,score_append]
    constructor <;> linarith
  by_cases a : Live w
  · simp only [flag,a,b,ite_true,ite_false,zero_mul,one_mul,sub_zero]
    have t : -1≤score [i] := by cases i <;> simp; linarith [kappa_bounds.1]
    rw [discounted,score_append,← add_assoc]
    exact trunc_bounds hr (by linarith [score_nonneg a.ballot])
  simp [flag,a,b]

theorem discount_mean (hz : 0<z) (r : ℝ) (w : Word) :
    (draw hz 1).mean (fun u => flag Live w*discounted r (w++u)) =
      tilt z r*keptCredit r w - ((tilt z r-1)/r)*flag Live w := by
  have e (u : Word) : discounted r (w++u) =
      (1-exp (-r*(1+score w))*factor r u)/r := by
    rw [discounted,truncExp,factor,← exp_add,score_append]
    congr 3
    ring
  simp_rw [e]
  rw [Law.lmul,Law.div,Law.sub,Law.const,Law.lmul,factor_mean hz,pow_one]
  unfold keptCredit discounted truncExp
  ring

theorem mean_cost (hz : 0<z) (hr : 0<r) (d : drift z=0) (w : Word) :
    let q := tilt z r*keptCredit r w - ((tilt z r-1)/r)*flag Live w -
      (draw hz 1).mean (fun u => keptCredit r (w++u))
    0≤q ∧ q ≤ credit Live w - (draw hz 1).mean (fun u => credit Live (w++u)) := by
  dsimp only
  rw [← discount_mean hz r w,← Law.sub]
  constructor
  · apply Law.ge
    intro u e
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (mem_words.mp e)
    exact (child_cost hr w i).1
  have h : credit Live w =
      (draw hz 1).mean (fun u => credit Live w+flag Live w*score u) := by
    rw [Law.add,Law.const,Law.lmul,score_mean hz d];ring
  rw [h,← Law.sub]
  apply Law.mono
  intro u e
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (mem_words.mp e)
  exact (child_cost hr w i).2

theorem retained_step (hz : 0<z) (hr : 0<r) (d : drift z=0) (n : ℕ) :
    let q := tilt z r*retained z r n - ((tilt z r-1)/r)*wins z n - retained z r (n+1)
    0≤q ∧ q ≤ capital z n - capital z (n+1) := by
  dsimp only
  rw [retained_mean hz,retained_mean hz,wins,mass_mean hz,capital,assets_mean hz,assets_mean hz,
    draw_split,draw_split,← Law.lmul,← Law.lmul,← Law.sub,← Law.sub,← Law.sub]
  exact ⟨Law.ge _ (fun w _ => (mean_cost hz hr d w).1),
    Law.mono _ (fun w _ => (mean_cost hz hr d w).2)⟩

end

end CollatzAnalysis.Survival
