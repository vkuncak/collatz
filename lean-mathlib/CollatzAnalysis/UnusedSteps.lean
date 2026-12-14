import CollatzAnalysis.RealBand
import CollatzAnalysis.EndpointPrice

/-!
# A second way to add the counts

A value first seen in column $j$ was already present at
the deadlines $j,j+1,\ldots,t-1$. There are $t-j$ such
deadlines. Thus the sum of unused times is exactly a sum
of counts for shorter tables. The cutoff stays fixed.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits
open Collatz.FirstRows (layer mem_seen mem_layer)

def unused (N t y : ℕ) :=
  ((range t).filter fun i => y ∈ destinations N i).card

theorem unused_eq {N j y : ℕ} (h : y∈layer Collatz.T N j) (t : ℕ) :
    unused N t y = t-j := by
  have e : ((range t).filter fun i => y ∈ destinations N i) = Ico j t := by
    ext i
    rw [mem_filter,mem_range,mem_Ico,destinations,List.mem_toFinset,mem_seen]
    constructor
    · rintro ⟨a,r,b,g⟩
      obtain ⟨x,p,d⟩ := mem_layer.mp h
      obtain ⟨z,q,w⟩ := mem_layer.mp g
      exact ⟨(p.unique q (d.trans w.symm)).1.trans_le b,a⟩
    rintro ⟨a,b⟩
    exact ⟨b,j,a,h⟩
  rw [unused,e,Nat.card_Ico]

noncomputable def unusedSum (N t : ℕ) (s : ℝ) :=
  ∑ y ∈ (destinations N t).filter (fun y : ℕ => N*s ≤ (y:ℝ)), unused N t y

theorem unused_sum (N t : ℕ) (s : ℝ) :
    unusedSum N t s = ∑ i ∈ range t, count N i s := by
  unfold unusedSum unused
  have e (y : ℕ) : ((range t).filter fun i => y∈destinations N i).card =
      ∑ i ∈ range t, if y∈destinations N i then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have a := table_increasing N (mem_range.mp hi).le
  have g : (((destinations N t).filter fun y : ℕ => N*s ≤ (y:ℝ)).filter
      fun y => y ∈ destinations N i) =
        (destinations N i).filter (fun y : ℕ => N*s ≤ (y:ℝ)) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨a h.1,h.2⟩,h.1⟩⟩
  rw [← sum_filter,g,sum_const,smul_eq_mul,mul_one,count]

noncomputable def unusedMean (N t : ℕ) (s : ℝ) :=
  (unusedSum N t s:ℝ)/count N t s

noncomputable def timeStock (N t : ℕ) (x : ℝ) :=
  exp x*((unusedSum N t (exp x):ℝ)/N)

theorem timeStock_eq (N t : ℕ) (x : ℝ) :
    timeStock N t x = ∑ i ∈ range t, scaledCount N i x := by
  simp only [timeStock,unused_sum,Nat.cast_sum,sum_div,mul_sum,scaledCount]

noncomputable def occupation (t : ℕ) (x : ℝ) :=
  ∑ i ∈ range t, bin i x

theorem occupation_pos (t : ℕ) (x : ℝ) : 0 ≤ occupation t x :=
  sum_nonneg (fun _ _ => bin_nonneg ..)

theorem count_bill {N : ℕ} (p : 0<N) (i : ℕ) (x : ℝ) :
    |scaledCount N i x-area i x| ≤ 2*bill N (i+1) := by
  have a : (0:ℝ)<N := by exact_mod_cast p
  have b : (2:ℝ)^i/(N*width i) ≤ 2^i/N :=
    div_le_div_of_nonneg_left (by positivity) a (le_mul_of_one_le_right a.le (width_one i))
  have r := bill_mono N (Nat.le_succ i)
  have d : 0 ≤ (i:ℝ)*2^i/N^2 := by positivity
  have u : 0 ≤ (2:ℝ)^i/(N*width i) := by have := width_pos i;positivity
  have v : |scaledCount N i x-area i x| ≤
      120*((2:ℝ)^i/(N*width i))+5*((i:ℝ)*2^i/N^2) :=
    finite_count p (exp_pos x).le i
  apply le_trans _ (mul_le_mul_of_nonneg_left r (show (0:ℝ)≤2 by norm_num))
  unfold bill
  linarith

theorem time_approx {N : ℕ} (p : 0<N) (t : ℕ) (x : ℝ) :
    |timeStock N t x-scaled x*occupation t x| ≤
      4*bill N t + ∑ i ∈ range t, |area i x-scaled x*bin i x| := by
  rw [timeStock_eq,occupation,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (add_le_add (bill_sum N t) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (abs_sub_le _ (area i x) _).trans
  exact add_le_add (count_bill p i x) le_rfl

theorem Fits.time_sum {N : ℕ → ℕ} (p : Fits N) (x : ℕ → ℝ) :
    Tendsto (fun t => (timeStock (N t) t (x t)-scaled (x t)*occupation t (x t))/width t)
      atTop (𝓝 0) := by
  obtain ⟨_,_,_,l,_⟩ := central_unconditional
  have v := (p.bill_small.const_mul 4).add (profile_sum area_front (l.comp tendsto_exp_atTop) x)
  rw [mul_zero,zero_add] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [p.pos] with t a
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (width_pos t),← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (time_approx a t _) (width_pos t).le

end CollatzAnalysis.Table
