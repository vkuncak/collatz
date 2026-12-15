import CollatzAnalysis.TableSize
import CollatzAnalysis.BinaryMinimum
import Collatz.RowMargin

/-!
# All times in a finite table

Discharge the binary minimum input and give the consequence of
the polynomial error bound for a single set of extra rows through
all deadlines. The guarantee on missed targets concerns every
visitor, so it suffices for recovering first dates.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

theorem above_period : WinsAbovePeriod := fun _ _ h => (binary_minimum h).1.mp

theorem all_margins (M n b : ℕ) : CoversMargin M n b ↔ marginTest M n b :=
  finite_margin above_period

theorem full_margin {n M b : ℕ} (h : 2^n-1≤M) :
    CoversMargin M n b ↔ margin n≤b :=
  margin_equiv above_period h

theorem largest_through (n : ℕ) :
    worstError (testTime n)=margin n ∧ ∀ t≤n, worstError t≤margin n :=
  through_exact above_period n

noncomputable def shortfall (A : ℕ) := min (tableGap (2*A)) (slope3/2)

theorem shortfall_bounds (A : ℕ) : 0<shortfall A ∧ shortfall A<slope3 :=
  ⟨lt_min (tableGap_pos _) (half_pos slope3_pos),
    lt_of_le_of_lt (min_le_right ..) (half_lt_self slope3_pos)⟩

noncomputable def endRows (A n : ℕ) := ⌊(slope3-shortfall A)*n⌋₊

theorem rows_le (A n : ℕ) :
    (endRows A n:ℝ) ≤ (slope3-shortfall A)*n :=
  Nat.floor_le (mul_nonneg (sub_nonneg.mpr (shortfall_bounds A).2.le) (Nat.cast_nonneg _))

theorem polynomial_margins (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, CoversMargin (n^A) n (endRows A n) := by
  let c := slope3-shortfall A
  have p : 0<c := sub_pos.mpr (shortfall_bounds A).2
  obtain ⟨K,u⟩ := eventually_atTop.1 (polynomial_error (2*A))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((K:ℝ)/c)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((1/c)^2))] with n b d
  have o := (div_le_iff₀ p).mp b
  have q : √(n:ℝ) ≤ c*n := by
    have g := (le_sqrt (by positivity) (by positivity)).mpr d
    have a := (div_le_iff₀ p).mp g
    linarith only [mul_le_mul_of_nonneg_right a (sqrt_nonneg (n:ℝ)),
      congrArg (fun z : ℝ => c*z) (sq_sqrt (Nat.cast_nonneg n))]
  intro t l N h y m
  have f : (excess t y:ℝ)≤c*n := by
    by_cases w : K≤t ∧ n≤t^2
    · have i : leastInput t y ≤ t^(2*A) := by
        rw [pow_mul]
        exact (le_of_lt ((miss_iff ..).mp m).1).trans (h.trans (Nat.pow_le_pow_left w.2 _))
      refine (u t w.1 y i).trans ?_
      have v := mul_le_mul_of_nonneg_right
        (sub_le_sub_left (show shortfall A≤tableGap (2*A) from min_le_left ..) slope3)
        (Nat.cast_nonneg (α:=ℝ) t)
      exact v.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast l) p.le)
    have z : (excess t y:ℝ)≤t := by
      exact_mod_cast (show excess t y≤t by have := excess_quarter t y;omega)
    push Not at w
    by_cases a : K≤t
    · have r : (t:ℝ)≤√(n:ℝ) :=
        (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast (w a).le)
      exact z.trans (r.trans q)
    have v : (t:ℝ) ≤ K := by exact_mod_cast (show t≤K by omega)
    exact z.trans (v.trans (by linarith))
  have t1 : excess t y≤endRows A n := Nat.le_floor f
  have t2 := ((miss_iff ..).mp m).2
  unfold excess at t1
  omega

theorem polynomial_patch (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N≤n^A, ∀ t≤n, ∀ y,
      patched N t (endRows A n) y ↔ y ∈ seen T N t := by
  filter_upwards [polynomial_margins A] with n h
  exact fun _ b _ l _ => h.recovers l b

end CollatzAnalysis.Survival
