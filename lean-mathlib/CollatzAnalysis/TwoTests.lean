import CollatzAnalysis.HalfVote
import CollatzAnalysis.HalfHeight

/-!
# Agreement of a time and height cut, independence of two height cuts

Given $k\le t$, the fixed height rule uses the same threshold
$Ne^{\gamma k}$ in every column. It agrees in weight with a cut
on discovery time. The moving height rule uses $Ne^{\gamma j}$
for a discovery at step $j$. The fraction of weight on which
they disagree tends to one half for *every* sequence of cuts.
For $N=256^n$, $t=8n$, $k=4n$, each of the four combinations
carries one quarter of the sum.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

theorem mismatch_symm (a b : Finset ℕ) : mismatch a b = mismatch b a := add_comm _ _

theorem mismatch_lipschitz (a b c : Finset ℕ) :
    |mismatch a c-mismatch b c| ≤ mismatch b a := by
  have h := mismatch_triangle a b c
  rw [mismatch_symm a b] at h
  rw [abs_le]
  constructor <;> linarith only [h,mismatch_triangle b a c]

variable {N k : ℕ → ℕ} {a : ℝ}

theorem Broad.opposite (p : Broad N) (e : ∀ᶠ t in atTop, k t ≤ t) :
    Tendsto (fun t => mismatch (fixedCut (N t) t (k t)) (Table.moving (N t) t) /
      heightSum (N t) t) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun t => mismatch (destinations (N t) (k t)) (Table.moving (N t) t) /
      heightSum (N t) t) atTop (𝓝 (1/2)) := by
    apply (p.every_forecast (fun t j => decide (j≤k t))).congr'
    filter_upwards [e] with t le
    rw [forecast_cut _ le]
  have d : Tendsto (fun t => mismatch (fixedCut (N t) t (k t)) (Table.moving (N t) t) /
      heightSum (N t) t - mismatch (destinations (N t) (k t)) (Table.moving (N t) t) /
      heightSum (N t) t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (p.close e)
    filter_upwards with t
    rw [Real.norm_eq_abs,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (heightSum (N t) t))]
    exact div_le_div_of_nonneg_right (mismatch_lipschitz ..) (by positivity)
  simpa only [sub_add_cancel,zero_add] using d.add h

theorem inter_ratio (a b : Finset ℕ) (C : ℝ) :
    tally (a ∩ b) / C = (tally a/C + tally b/C - mismatch a b/C)/2 := by
  rw [mismatch_eq]
  ring

theorem Broad.both (p : Broad N) (e : ∀ᶠ t in atTop, k t≤t) (top : Tendsto k atTop atTop)
    (frac : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 a)) :
    Tendsto (fun t => tally (fixedCut (N t) t (k t) ∩ Table.moving (N t) t) /
      heightSum (N t) t) atTop (𝓝 (a/2)) := by
  have c := (((p.fixed e top frac).add p.own).sub (p.opposite e)).div_const 2
  rw [add_sub_cancel_right] at c
  apply c.congr
  intro t
  rw [inter_ratio,tally_moving]

def ownList (n : ℕ) := moving (256^n) (8*n)

theorem small_eq (n : ℕ) : fixedCut (256^n) (8*n) (4*n) = small n := by
  ext y
  rw [fixedCut,small,sample,mem_filter,mem_filter,← own_cut _ _ _,central_exp,
    ← eight_exp,eight_cut]
  norm_cast

theorem opposite_halves :
    Tendsto (fun n => mismatch (small n) (ownList n) / tally (sample n)) atTop (𝓝 (1/2)) := by
  have h := dyadic.broad.opposite (k:=fun t => t/2)
    (Eventually.of_forall fun _ => Nat.div_le_self ..)
  apply (h.comp eight_top).congr
  intro n
  simp only [Function.comp_apply,eight_start,show 8*n/2=4*n by omega,small_eq,
    ownList,sample,tally_table]

theorem moving_half :
    Tendsto (fun n => tally (ownList n)/tally (sample n)) atTop (𝓝 (1/2)) := by
  apply (own_half.comp eight_top).congr
  intro n
  simp only [Function.comp_apply,eight_start,ownList,sample,tally_moving,tally_table]

theorem quarter :
    Tendsto (fun n => tally (small n ∩ ownList n)/tally (sample n)) atTop (𝓝 (1/4)) := by
  have h := ((small_half.add moving_half).sub opposite_halves).div_const 2
  rw [show ((1:ℝ)/2+1/2-1/2)/2 = 1/4 by norm_num] at h
  apply h.congr
  intro n
  rw [inter_ratio]
  rfl

theorem only_fixed :
    Tendsto (fun n => tally (small n \ ownList n)/tally (sample n)) atTop (𝓝 (1/4)) := by
  have h := small_half.sub quarter
  rw [show (1:ℝ)/2-1/4=1/4 by norm_num] at h
  apply h.congr
  intro n
  rw [inter_sub,sub_div]
  rfl

theorem only_moving :
    Tendsto (fun n => tally (ownList n \ small n)/tally (sample n)) atTop (𝓝 (1/4)) := by
  have h := moving_half.sub quarter
  rw [show (1:ℝ)/2-1/4=1/4 by norm_num] at h
  apply h.congr
  intro n
  rw [inter_sub,sub_div,inter_comm]

theorem neither :
    Tendsto (fun n => tally (sample n \ (small n ∪ ownList n))/tally (sample n))
      atTop (𝓝 (1/4)) := by
  have h := ((small_half.add moving_half).sub quarter).const_sub 1
  rw [show (1:ℝ)-(1/2+1/2-1/4)=1/4 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have l : small n ∪ ownList n ⊆ sample n :=
    union_subset (filter_subset ..) (moving_sub ..)
  have b : tally (small n ∪ ownList n) + tally (small n ∩ ownList n) =
      tally (small n) + tally (ownList n) := sum_union_inter ..
  have u : 0 < tally (sample n) := by
    have e : 1 ∈ sample n := by
      rw [sample,destinations,List.mem_toFinset,Collatz.FirstRows.all_seen]
      exact ⟨1,0,by exact_mod_cast (one_lt_pow₀ (by norm_num : (1:ℕ)<256) (by omega : n ≠ 0)),by omega,rfl⟩
    have g := tally_mono (singleton_subset_iff.mpr e)
    exact lt_of_lt_of_le (by simp [tally] : 0 < tally {1}) g
  rw [inter_sub,inter_eq_right.mpr l,sub_div,div_self u.ne',eq_sub_of_add_eq b,sub_div,add_div]
  rfl

theorem four_quarters :
    Tendsto (fun n => tally (small n ∩ ownList n)/tally (sample n)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun n => tally (small n \ ownList n)/tally (sample n)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun n => tally (ownList n \ small n)/tally (sample n)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun n => tally (sample n \ (small n ∪ ownList n))/tally (sample n))
      atTop (𝓝 (1/4)) :=
  ⟨quarter,only_fixed,only_moving,neither⟩

end CollatzAnalysis.Table
