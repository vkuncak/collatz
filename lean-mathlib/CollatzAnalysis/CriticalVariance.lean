import CollatzAnalysis.CriticalUpper

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# The second moment pays only for surviving steps

Before testing a new child, one more step adds the
variance $\kappa-1$ to the conditional mean square.
Rejecting children can only lower that square. Thus
the total cost up to time $n$ is at most the variance
times the expected number of steps taken before rejection.
Cauchy–Schwarz then bounds the chance of winning from below.
-/

variable {z : ℝ}

theorem step_variance (hz : 0<z) (d : drift z=0) :
    (draw hz 1).mean (fun u => score u ^ 2)=kappa-1 := by
  rw [draw_step,draw_zero,draw_zero,score_fall,score_rise,div_eq_iff (by positivity)]
  rw [drift_eq hz,div_eq_zero_iff] at d
  have e := d.resolve_right (by positivity)
  linarith [congrArg (kappa*·) e]

theorem conditional_square (hz : 0<z) (d : drift z=0) (w : Word) :
    (draw hz 1).mean (fun u => credit Live (w++u)^2)≤
      credit Live w^2 + flag Live w*(kappa-1) := by
  calc
    _ ≤ (draw hz 1).mean (fun u => credit Live w^2 + (2*credit Live w)*score u +
        flag Live w*score u^2) := by
      apply Law.mono
      intro u _
      by_cases a : Live w
      · simp only [credit,flag,a,ite_true,one_mul,score_append]
        split
        · ring_nf; exact le_rfl
        linarith [sq_nonneg (1+score w+score u)]
      have b : ¬Live (w++u) := fun h => a h.prefix
      simp [credit,flag,a,b]
    _ = _ := by
      rw [Law.add,Law.add,Law.const,Law.lmul,score_mean hz d,Law.lmul,step_variance hz d]
      ring

theorem capital_second (hz : 0<z) (d : drift z=0) (n : ℕ) :
    (draw hz n).mean (fun w => credit Live w^2)≤
      1+(kappa-1)*partialSum (wins z) n := by
  induction n with
  | zero =>
    rw [draw_zero]
    simp [partialSum,credit,flag]
    split <;> norm_num
  | succ n ih =>
    rw [draw_split]
    refine (Law.mono _ (fun w _ => conditional_square hz d w)).trans ?_
    rw [Law.add,Law.rmul,← mass_mean hz,partial_step]
    unfold wins at *
    linarith

theorem finite_cauchy {α : Type} (L : Law α) (f g : α → ℝ) :
    L.mean (fun x => f x*g x)^2 ≤ L.mean (fun x => f x^2)*L.mean (fun x => g x^2) := by
  have h := sum_mul_sq_le_sq_mul_sq L.support (fun x => √(L.mass x)*f x)
    (fun x => √(L.mass x)*g x)
  simp only [mul_pow,mul_mul_mul_comm (√(_ : ℝ)) _ (√(_ : ℝ)) _,
    ← pow_two,sq_sqrt (L.nonneg _)] at h
  exact h

theorem capital_square (hz : 0<z) (d : drift z=0) (n : ℕ) :
    reserve z ^ 2≤wins z n*(1+(kappa-1)*partialSum (wins z) n) := by
  have b : BddBelow (Set.range (capital z)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact capital_nonneg hz i
  have a : reserve z≤capital z n := ciInf_le b n
  refine le_trans (pow_le_pow_left₀ (reserve_pos hz d).le a 2) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (capital_second hz d n) (mass_nonneg hz Live n))
  rw [capital,assets_mean hz,wins,mass_mean hz]
  have k := finite_cauchy (draw hz n) (flag Live) (credit Live)
  have g : (fun w => flag Live w*credit Live w)=credit Live := by
    funext w;unfold credit flag;split <;> ring
  have f : (fun w => flag Live w^2)=flag Live := by
    funext w;unfold flag;split <;> ring
  rw [g,f] at k
  exact k

end

end CollatzAnalysis.Survival
