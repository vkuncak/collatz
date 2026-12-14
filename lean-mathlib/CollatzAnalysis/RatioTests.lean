import CollatzAnalysis.FixedRatio

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# One error bound for all bounded questions about the ratio

No continuity is required of a test. For example we can ask
whether the ratio equals a specified rational number. We
work with finite words and take the limit of the finite means.
-/

variable {z : ℝ} {m n : ℕ}

def testMean (hz : 0<z) (f : ℝ → ℝ) (n : ℕ) :=
  (draw hz n).mean fun w => f (barrier w)

def testLimit (hz : 0<z) (f : ℝ → ℝ) := limUnder atTop (testMean hz f)

def UnitTest (f : ℝ → ℝ) := ∀ b ∈ Set.Icc (0:ℝ) 1, f b ∈ Set.Icc (0:ℝ) 1

theorem prefix_mean (hz : 0<z) (l : m≤n) (f : Word → ℝ) :
    (draw hz n).mean (fun w => f (w.take m))=(draw hz m).mean f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [draw_split]
  apply Law.cong
  intro p h
  have e : p.length=m := mem_words.mp h
  rw [← (draw hz k).const (f p)]
  apply Law.cong
  intro v _
  rw [← e,List.take_left]

theorem stable_test (hz : 0<z) (m n : ℕ) (f : Word → ℝ → ℝ)
    (h : ∀ w, UnitTest (f w)) :
    |(draw hz n).mean (fun w => f w (barrier (w.take m))) -
      (draw hz n).mean (fun w => f w (barrier w))|≤1-mass z (frozen m) n := by
  rw [← Law.sub,mass_mean hz,← (draw hz n).const 1,← Law.sub]
  refine ((draw hz n).abs_le _).trans ?_
  apply Law.mono
  intro w _
  rw [flag]
  split
  · next a => rw [show barrier w=barrier (w.take m) from a];simp
  have p := h w _ (barrier_mem (w.take m))
  have q := h w _ (barrier_mem w)
  exact abs_le.mpr ⟨by linarith [q.2,p.1],by linarith [p.2,q.1]⟩

theorem test_cost (hz : 0<z) (l : m≤n) (f : ℝ → ℝ) (h : UnitTest f) :
    dist (testMean hz f m) (testMean hz f n) ≤ 1-share z (frozen m) := by
  rw [testMean,testMean,Real.dist_eq,← prefix_mean hz l (fun w => f (barrier w))]
  exact (stable_test hz m n (fun _ => f) (fun _ => h)).trans
    (sub_le_sub_left (frozen_later hz m n) _)

theorem dead_frozen {w : Word} (m : ℕ) (h : ¬Live (w.take m)) : frozen m w := by
  have a : barrier (w.take m)=1 := by simp [barrier,h]
  have l := barrier_le (w.take m) (w.drop m)
  rw [List.take_append_drop] at l
  exact le_antisymm ((barrier_mem w).2.trans_eq a.symm) l

theorem frozen_winners (hz : 0<z) (m : ℕ) : 1-wins z m ≤ share z (frozen m) := by
  apply ge_of_tendsto (probability_limit hz (frozen_closed m))
  filter_upwards [eventually_ge_atTop m] with n h
  rw [wins,mass_mean hz,mass_mean hz,← prefix_mean hz h (flag Live),
    ← (draw hz n).const 1,← Law.sub]
  apply Law.mono
  intro w _
  by_cases a : Live (w.take m)
  · simp [flag,a];split <;> norm_num
  simp [flag,a,dead_frozen m a]

theorem vanishing_wins (hz : 0<z) (d : drift z≤0) :
    Tendsto (wins z) atTop (𝓝 0) := by
  rcases d.eq_or_lt with h|h
  · exact critical_vanish hz h
  obtain ⟨b,p,q,f⟩ := negative_drift hz h
  exact squeeze_zero (mass_nonneg hz Live) f (tendsto_pow_atTop_nhds_zero_of_lt_one p.le q)

theorem always_frozen (hz : 0<z) :
    Tendsto (fun m => share z (frozen m)) atTop (𝓝 1) := by
  rcases lt_or_ge 0 (drift z) with h|h
  · exact frozen_limit hz h
  have f := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))
  have a := f.sub (vanishing_wins hz h)
  rw [sub_zero] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a f (frozen_winners hz)
    (fun n => (frozen_later hz n n).trans (mass_le_one hz _ _))

theorem test_converges (hz : 0<z) {f : ℝ → ℝ} (h : UnitTest f) :
    Tendsto (testMean hz f) atTop (𝓝 (testLimit hz f)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' (fun m => 1-share z (frozen m))
    (fun _ _ l => test_cost hz l f h)
  simpa using (always_frozen hz).const_sub 1

theorem uniform_error (hz : 0<z) {f : ℝ → ℝ} (h : UnitTest f) (m : ℕ) :
    |testMean hz f m-testLimit hz f| ≤ 1-share z (frozen m) := by
  rw [← Real.dist_eq]
  apply le_of_tendsto (tendsto_const_nhds.dist (test_converges hz h))
  filter_upwards [eventually_ge_atTop m] with n l
  exact test_cost hz l f h

end

end CollatzAnalysis.Survival
