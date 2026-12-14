import CollatzAnalysis.GridPowers
import CollatzAnalysis.PowerThreshold

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# Freezing a ratio while the grid moves

For any fixed positive odds, the ratio may be read early
and the normalized endpoint late. The number of grid points,
the grid span and the positive power can still vary. The
first two estimates separate the two errors.
-/

def predictionMean {z : ℝ} (hz : 0<z) (N n : ℕ) (R s : ℝ) :=
  (draw hz n).mean (fun w => grid N R s (barrier w) (Mixing.endpoint w))

def earlyMean {z : ℝ} (hz : 0<z) (N n m : ℕ) (R s : ℝ) :=
  (draw hz n).mean (fun w => grid N R s (barrier (w.take m)) (Mixing.endpoint w))

variable {z R s ε c : ℝ} {N m n k : ℕ}

theorem grid_freeze (hz : 0<z) (hs : 0<s) (p : 0<R) (a : R≤N) (m n : ℕ) :
    |earlyMean hz N n m R s-predictionMean hz N n R s|≤
      (1+1/R)*(1-share z (frozen m)) := by
  have h : 0<1+1/R := by positivity
  have u (w : Word) : UnitTest (fun b => grid N R s b (Mixing.endpoint w)/(1+1/R)) := by
    intro b _
    obtain ⟨q,l⟩ := grid_mem (endpoint_mem w) hs.le p a b
    exact ⟨div_nonneg q h.le,(div_le_one h).mpr l⟩
  have f := (stable_test hz m n _ u).trans (sub_le_sub_left (frozen_later hz m n) _)
  rw [Law.div,Law.div,← sub_div,abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm] at f
  exact f

theorem grid_independent (hz : 0<z) (hs : 0<s) (p : 0<R) (a : R≤N)
    (e : ∀ (u : Word) (t : ℝ), 0≤t → t≤1 → |cdf hz Mixing.endpoint k u t-t|≤ε) (m : ℕ) :
    |earlyMean hz N (m+k) m R s-testMean hz (clipped s) m|≤2*ε/R := by
  rw [earlyMean,draw_split,testMean,← Law.sub]
  refine ((draw hz m).abs_le _).trans ?_
  apply Law.le
  intro u h
  have l := mem_words.mp h
  have d (w : Word) : (u++w).take m=u := by rw [← l,List.take_left]
  simp only [d]
  exact grid_error (draw hz k) (fun w => Mixing.endpoint (u++w))
    (fun w => endpoint_mem _) (fun t ht => e u t ht.1 ht.2) hs p a (barrier_mem u)

theorem moving_error (hz : 0<z) (hs : 0<s) (p : 0<R) (a : R≤N)
    (e : ∀ (u : Word) (t : ℝ), 0≤t → t≤1 → |cdf hz Mixing.endpoint k u t-t|≤ε) (m : ℕ) :
    |predictionMean hz N (m+k) R s-testLimit hz (clipped s)| ≤
      (2+1/R)*(1-share z (frozen m))+2*ε/R := by
  have x := abs_le.mp (grid_freeze hz hs p a m (m+k))
  have y := abs_le.mp (grid_independent hz hs p a e m)
  have z := abs_le.mp (uniform_error hz (clipped_test hs) m)
  exact abs_le.mpr ⟨by linarith [x.2,y.1,z.1],by linarith [x.1,y.2,z.2]⟩

theorem grid_uniform (hz : 0<z) (hc : 0<c) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (R s : ℝ), c≤R → R≤N → 0<s →
      |predictionMean hz N n R s-testLimit hz (clipped s)|<ε := by
  have u : Tendsto (fun m => (2+1/c)*(1-share z (frozen m))) atTop (𝓝 0) := by
    simpa using ((always_frozen hz).const_sub 1).const_mul (2+1/c)
  obtain ⟨m,q⟩ := (u.eventually (gt_mem_nhds (half_pos he))).exists
  let δ := ε*c/4
  have dp : 0<δ := by unfold δ;positivity
  obtain ⟨K,t⟩ := eventually_atTop.1 (endpoint_uniform hz δ dp)
  filter_upwards [eventually_ge_atTop (m+K)] with n l N R s r a hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right m K).trans l)
  have y := t k (by omega)
  refine (moving_error hz hs (hc.trans_le r) a (k:=k)
    (fun u i h j => (y u i h j).le) m).trans_lt ?_
  have fp : 0≤1-share z (frozen m) :=
    sub_nonneg.mpr ((frozen_later hz m m).trans (mass_le_one hz _ _))
  have g := (mul_le_mul_of_nonneg_right (add_le_add_right (one_div_le_one_div_of_le hc r) 2)
    fp).trans_lt q
  have i : 2*δ/R≤ε/2 := by
    refine (div_le_div_of_nonneg_left (by positivity) hc r).trans_eq ?_
    unfold δ
    field_simp
    ring
  exact (add_lt_add_of_lt_of_le g i).trans_eq (add_halves ε)

end

end CollatzAnalysis.Survival
