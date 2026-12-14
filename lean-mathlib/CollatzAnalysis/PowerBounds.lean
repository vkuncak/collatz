import CollatzAnalysis.PowerTables

/-!
# Three ranges of powers

The factor is below one for powers strictly between zero and
one, equals one at power one, and exceeds one thereafter.
For sublinear powers we can estimate new entries with a larger
power, since all entries below N were present at the start.
This also covers counting, the power zero.
-/

namespace CollatzAnalysis.Powers

open Collatz Collatz.FirstRows Collatz.ResidueProduct Table Finset
open scoped Classical

theorem scale_pos (p : ℝ) {N : ℕ} (n : 0<N) : 0 < scale p N := by
  unfold scale
  positivity

theorem scale_nn (p : ℝ) (N : ℕ) : 0 ≤ scale p N := by unfold scale; positivity

theorem mass_nn (p : ℝ) (S : Finset ℕ) : 0≤mass p S := sum_nonneg fun _ _ => by positivity

theorem start_here (N t : ℕ) : range N ⊆ destinations N t := by
  intro y e
  rw [destinations,List.mem_toFinset,all_seen]
  exact ⟨y,0,mem_range.mp e,Nat.zero_le t,by simp [orbit]⟩

theorem initial {N : ℕ} {p : ℝ} (hp : 0≤p) (n : 2≤N) (t : ℕ) :
    scale p N ≤ scale p 3 * total p N t := by
  let d := N/2
  have h : N ≤ 3*d := by omega
  have a := scale_mono hp h
  rw [scale_mul] at a
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (scale_nn ..))
  have sub : (range d).image (d+·) ⊆ destinations N t := by
    intro y e
    obtain ⟨j,r,rfl⟩ := mem_image.mp e
    exact start_here N t (mem_range.mpr (by have := mem_range.mp r; omega))
  refine le_trans ?_ (mass_mono p sub)
  rw [mass,sum_image (by simp [Set.InjOn])]
  calc
    _ = ∑ _ ∈ range d, (d:ℝ)^p := by simp [scale]
    _ ≤ _ := sum_le_sum fun j _ => Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Nat.le_add_right d j)) hp

theorem included {N i t : ℕ} (h : i≤t) : destinations N i ⊆ destinations N t := by
  intro y e
  simp only [destinations,List.mem_toFinset,all_seen] at *
  obtain ⟨x,j,f,u,rfl⟩ := e
  exact ⟨x,j,f,u.trans h,rfl⟩

theorem gap {N i t : ℕ} (p : ℝ) (h : i≤t) :
    total p N t - total p N i = mass p (destinations N t \ destinations N i) := by
  rw [total,total,mass,mass,mass,sum_sdiff_eq_sub (included h)]

theorem raise_power {N i t : ℕ} {p q : ℝ} (l : p≤q) (h : i≤t) :
    scale q N * (total p N t - total p N i) ≤
      scale p N * (total q N t - total q N i) := by
  rw [gap p h,gap q h,mass,mass,mul_sum,mul_sum]
  refine sum_le_sum fun y e => ?_
  have g : N≤y := le_of_not_gt fun b => (mem_sdiff.mp e).2 (start_here N i (mem_range.mpr b))
  by_cases u : N=0
  · simp [scale,u]
  have r : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero u
  have w : (N:ℝ)≤y := by exact_mod_cast g
  have j := Real.rpow_le_rpow r.le w (sub_nonneg.mpr l)
  conv_lhs => rw [scale,show q=p+(q-p) by ring,Real.rpow_add r]
  conv_rhs => rw [scale,show q=p+(q-p) by ring,Real.rpow_add (r.trans_le w)]
  calc
    _ = (N:ℝ)*N^p*y^p*N^(q-p) := by ring
    _ ≤ (N:ℝ)*N^p*y^p*y^(q-p) := mul_le_mul_of_nonneg_left j (by positivity)
    _ = _ := by ring

theorem small_geometric {r : ℝ} (a : 0≤r) (b : r<1) {i t : ℕ} (h : i≤t) :
    ∑ j ∈ Ico i t, r^j ≤ r^i/(1-r) := by
  rw [le_div_iff₀ (by linarith),geom_sum_Ico_mul_neg _ h]
  exact sub_le_self _ (pow_nonneg a t)

theorem large_geometric {r : ℝ} (a : 1<r) (t : ℕ) :
    ∑ j ∈ range (t+1), r^j ≤ r^t*r/(r-1) := by
  rw [le_div_iff₀ (by linarith),geom_sum_mul,pow_succ]
  exact sub_le_self _ zero_le_one

theorem light_tail {N i t : ℕ} {p q : ℝ}
    (l : p≤q) (a : 0<q) (b : q<1) (n : 2^t≤N) (h : i≤t) :
    total p N t - total p N i ≤ scale p N * (scale q 2 * (factor q ^ (i+1)/(1-factor q))) := by
  have c := (left_out a.le n i h).trans (mul_le_mul_of_nonneg_left
    (small_geometric (positive q).le (below a b) (Nat.succ_le_succ h)) (mul_nonneg (scale_nn ..) (scale_nn ..)))
  apply le_of_mul_le_mul_left _ (scale_pos q ((by positivity : 0<2^t).trans_le n))
  exact ((raise_power l h).trans (mul_le_mul_of_nonneg_left c (scale_nn ..))).trans_eq (by ring)

theorem heavy_upper {N t : ℕ} {p : ℝ} (a : 1<p) (n : 2^t≤N) :
    total p N t ≤ scale p 2 * (factor p/(factor p-1)) * (scale p N * factor p ^ t) := by
  have e := above a
  refine (upper (by linarith : 0≤p) n).trans ?_
  exact (mul_le_mul_of_nonneg_left (large_geometric e t) (mul_nonneg (scale_nn ..) (scale_nn ..))).trans_eq (by ring)

end CollatzAnalysis.Powers
