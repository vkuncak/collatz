import CollatzAnalysis.HighFraction
import CollatzAnalysis.TwoTests

/-!
# Two equal-sized groups with very different sums

Early means seen by step 4n inclusive. Late means new
after 4n and by 8n. For each fixed b≥1, count values at
least b·432^n in either group. Both give the same limiting
fraction of the original count. Yet the early group
accounts for a vanishing share of the sum.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

noncomputable def later (b : ℝ) (n : ℕ) := over b n (8*n) \ over b n (4*n)

theorem over_subset (b : ℝ) (n : ℕ) : over b n (4*n) ⊆ over b n (8*n) :=
  filter_subset_filter _ (table_increasing _ (by omega))

theorem later_count {b : ℝ} (p : 0<b) :
    Tendsto (fun n => ((later b n).card:ℝ)/(large n).card) atTop (𝓝 (1/(2*b))) := by
  have t := (over_ratio p).sub (early_count p)
  rw [show 1/b-1/(2*b)=1/(2*b) by ring] at t
  apply t.congr'
  filter_upwards with n
  rw [later,card_sdiff_of_subset (over_subset b n),Nat.cast_sub (card_le_card (over_subset b n)),
    sub_div]

theorem early_set (n : ℕ) : over 1 n (4*n)=destinations (256^n) (4*n) \ small n := by
  ext y
  have a := table_increasing (256^n) (show 4*n≤8*n by omega)
  simp only [over,small,sample,mem_filter,Finset.mem_sdiff,one_mul]
  norm_cast
  constructor
  · rintro ⟨p,k⟩
    exact ⟨p,fun f => k.not_gt f.2⟩
  rintro ⟨p,k⟩
  exact ⟨p,le_of_not_gt fun u => k ⟨a p,u⟩⟩

theorem early_bound (n : ℕ) : tally (over 1 n (4*n)) ≤ distance (256^n) (8*n) (4*n) := by
  rw [early_set,distance,small_eq,mismatch]
  exact le_add_of_nonneg_right (tally_nonneg _)

theorem early_sum :
    Tendsto (fun n => tally (over 1 n (4*n))/tally (sample n)) atTop (𝓝 0) := by
  have h := dyadic.broad.close (k:=fun t => t/2)
    (Eventually.of_forall fun _ => Nat.div_le_self ..)
  apply squeeze_zero _ _ (h.comp eight_top)
  · exact fun _ => div_nonneg (tally_nonneg _) (tally_nonneg _)
  intro n
  simp only [Function.comp_apply,eight_start,show 8*n/2=4*n by omega,sample,tally_table]
  exact div_le_div_of_nonneg_right (early_bound n) (by positivity)

theorem high_partition (n : ℕ) : tally (large n) = tally (sample n) - tally (small n) := by
  have z : large n = sample n \ small n := by
    ext y
    simp only [large,small,mem_filter,Finset.mem_sdiff]
    grind
  have sub : small n ⊆ sample n := filter_subset _ _
  rw [z,inter_sub,inter_eq_right.mpr sub]

theorem large_sum :
    Tendsto (fun n => tally (large n)/tally (sample n)) atTop (𝓝 (1/2)) := by
  have h := small_half.const_sub 1
  rw [show 1-(1:ℝ)/2=1/2 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have p : 0<tally (sample n) := by
    apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
    refine ⟨1,?_,by norm_num⟩
    rw [sample,destinations,List.mem_toFinset,Collatz.FirstRows.all_seen]
    exact ⟨1,0,one_lt_pow₀ (by norm_num) hn.ne',Nat.zero_le _,rfl⟩
  rw [high_partition,sub_div,div_self p.ne']
  rfl

theorem later_sum :
    Tendsto (fun n => tally (later 1 n)/tally (sample n)) atTop (𝓝 (1/2)) := by
  have h := large_sum.sub early_sum
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [later,inter_sub,inter_eq_right.mpr (over_subset 1 n),over_one,sub_div]

theorem base_many :
    ∀ᶠ n in atTop, 0<(large n).card := by
  obtain ⟨L,a,_,l,_⟩ := central_unconditional
  filter_upwards [(large_count l).eventually (lt_mem_nhds (show 0<L by linarith))] with n e
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at e

theorem per_group {A B : ℕ → Finset ℕ} {b : ℝ}
    (la : Tendsto (fun n => ((A n).card:ℝ)/(large n).card) atTop (𝓝 (1/(2*b))))
    (lb : Tendsto (fun n => ((B n).card:ℝ)/(large n).card) atTop (𝓝 (1/(2*1)))) :
    Tendsto (fun n => ((A n).card:ℝ)/(B n).card) atTop (𝓝 (1/b)) := by
  have h := la.div lb (by norm_num)
  rw [show 1/(2*b)/(1/(2*1))=1/b by ring] at h
  apply h.congr'
  filter_upwards [base_many] with n p
  rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : ((large n).card:ℝ)≠0)]

theorem same_tails {b : ℝ} (p : 1≤b) :
    Tendsto (fun n => ((over b n (4*n)).card:ℝ)/(over 1 n (4*n)).card) atTop (𝓝 (1/b)) ∧
    Tendsto (fun n => ((later b n).card:ℝ)/(later 1 n).card) atTop (𝓝 (1/b)) :=
  ⟨per_group (early_count (by linarith)) (early_count one_pos),
   per_group (later_count (by linarith)) (later_count one_pos)⟩

theorem equal_counts :
    Tendsto (fun n => ((over 1 n (4*n)).card:ℝ)/(large n).card) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => ((later 1 n).card:ℝ)/(large n).card) atTop (𝓝 (1/2)) := by
  simpa using And.intro (early_count one_pos) (later_count one_pos)

theorem unequal_sums :
    Tendsto (fun n => tally (over 1 n (4*n))/tally (large n)) atTop (𝓝 0) ∧
    Tendsto (fun n => tally (later 1 n)/tally (large n)) atTop (𝓝 1) := by
  have w : ∀ᶠ n in atTop, 0<tally (sample n) := by
    filter_upwards [large_sum.eventually (lt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n h
    by_contra! q
    have e := le_antisymm q (tally_nonneg _)
    simp [e] at h
  have a := early_sum.div large_sum (by norm_num)
  have b := later_sum.div large_sum (by norm_num)
  norm_num at a b
  constructor
  · apply a.congr'
    filter_upwards [w] with n p
    rw [Pi.div_apply,div_div_div_cancel_right₀ p.ne']
  apply b.congr'
  filter_upwards [w] with n p
  rw [Pi.div_apply,div_div_div_cancel_right₀ p.ne']

end CollatzAnalysis.Table
