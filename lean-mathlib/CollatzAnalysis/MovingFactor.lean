import CollatzAnalysis.EarlySum

/-!
# How high can the factor grow?

Keep using the 256^n starts and columns 0 through 8n. The
original cut is X=432^n. Turn a count above bX into a
dimensionless quantity by multiplying by b and dividing
by the full count above X. This allows b itself to grow.

The two ends of the second half have different roles. The
early count changes when log b is comparable to the width
at 4n. For the total count the corresponding condition is
on the gap 4n·speed − log b at the final deadline 8n.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

noncomputable def raised (n i : ℕ) (b : ℝ) :=
  b*((over b n i).card:ℝ)/(large n).card

variable {b : ℕ → ℝ} {q z K : ℝ}

theorem scaled_to_raised {i : ℕ → ℕ}
    (p : ∀ᶠ n in atTop, 0<b n) (pos : 0<K)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (a : Tendsto (fun n => scaledCount (2^(8*n)) (i n) (speed*(4*n:ℕ)+log (b n)))
      atTop (𝓝 (K*q))) :
    Tendsto (fun n => raised n (i n) (b n)) atTop (𝓝 q) := by
  have r := a.div (large_count l) pos.ne'
  rw [mul_div_cancel_left₀ _ pos.ne'] at r
  apply r.congr'
  filter_upwards [p] with n u
  rw [Pi.div_apply,over_scale u,← mul_assoc,
    mul_div_mul_right _ _ (by positivity : ((27:ℝ)/4096)^n≠0),raised]

theorem raised_total (p : ∀ᶠ n in atTop, 1≤b n)
    (r : Tendsto (fun n => (speed*(4*n:ℕ)-log (b n))/width (8*n)) atTop atTop) :
    Tendsto (fun n => raised n (8*n) (b n)) atTop (𝓝 1) := by
  obtain ⟨L,a,_,l,_⟩ := central_unconditional
  have v : 0<L := by linarith
  apply scaled_to_raised (p.mono (fun _ h => zero_lt_one.trans_le h)) v l
  rw [mul_one]
  apply dyadic.earlier eight_top (Eventually.of_forall fun _ => le_rfl)
  apply (below_limits (t:=fun n => 8*n) (x:=fun n => speed*(4*n:ℕ)+log (b n)) l ?_ ?_).1
  · apply tendsto_atTop_mono' _ _ ((tendsto_natCast_atTop_atTop.comp four_top).const_mul_atTop
      speed_pos)
    filter_upwards [p] with n u
    exact le_add_of_nonneg_right (log_nonneg u)
  apply r.congr'
  filter_upwards with n
  change _ = (speed*(8*n:ℕ)-(speed*(4*n:ℕ)+log (b n)))/width (8*n)
  push_cast
  ring

theorem raised_early (p : ∀ᶠ n in atTop, 0<b n)
    (r : Tendsto (fun n => log (b n)/width (4*n)) atTop (𝓝 z)) (cl : BinomialLimit z q) :
    Tendsto (fun n => raised n (4*n) (b n)) atTop (𝓝 q) := by
  obtain ⟨L,a,_,l,_⟩ := central_unconditional
  have v : 0<L := by linarith
  apply scaled_to_raised p v l
  apply dyadic.at_time eight_top (Eventually.of_forall fun n => by omega) four_top l cl
  simpa only [add_sub_cancel_left] using r

theorem raised_far (p : ∀ᶠ n in atTop, 0<b n)
    (r : Tendsto (fun n => log (b n)/width (4*n)) atTop atTop) :
    Tendsto (fun n => raised n (4*n) (b n)) atTop (𝓝 0) := by
  obtain ⟨L,a,_,l,_⟩ := central_unconditional
  have v : 0<L := by linarith
  apply scaled_to_raised p v l
  rw [mul_zero]
  apply dyadic.too_soon eight_top (Eventually.of_forall fun n => by omega)
  simpa only [Ahead,add_sub_cancel_left,width] using r

theorem raised_later {q : ℝ}
    (a : Tendsto (fun n => raised n (8*n) (b n)) atTop (𝓝 1))
    (e : Tendsto (fun n => raised n (4*n) (b n)) atTop (𝓝 q)) :
    Tendsto (fun n => b n*(later (b n) n).card/(large n).card) atTop (𝓝 (1-q)) := by
  apply (a.sub e).congr'
  filter_upwards with n
  rw [later,Finset.card_sdiff_of_subset (over_subset ..),
    Nat.cast_sub (Finset.card_le_card (over_subset ..)),mul_sub,sub_div]
  rfl

theorem early_dyadic {t j : ℕ → ℕ} (top : Tendsto t atTop atTop)
    (r : Tendsto (fun n => (j n:ℝ)/width (4*t n)) atTop (𝓝 0)) :
    Tendsto (fun n => raised (t n) (4*t n) (2^j n)) atTop (𝓝 (1/2)) := by
  refine along_clock (g:=fun m k : ℕ => (k:ℝ)/width (4*m))
    (f:=fun m k => raised m (4*m) (2^k)) (x₀:=fun _ => 0) ?_ ?_ top r
  · simp only [Nat.cast_zero,zero_div]
    exact tendsto_const_nhds
  intro y l
  apply raised_early (b:=fun n => 2^y n) (Eventually.of_forall fun _ => by positivity)
    _ binomial_midpoint
  have q := l.mul_const (log 2)
  rw [zero_mul] at q
  apply q.congr'
  filter_upwards with n
  rw [log_pow,div_mul_eq_mul_div]

theorem early_uniform : ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, ∀ j : ℕ,
    (j:ℝ)≤c*width (4*n) → 1/4 ≤ raised n (4*n) (2^j) := by
  by_contra! h
  have ex (k : ℕ) : ∃ n, k≤n ∧ ∃ j : ℕ,
      (j:ℝ)≤1/width k*width (4*n) ∧ raised n (4*n) (2^j)<1/4 :=
    frequently_atTop.mp (h (1/width k) (one_div_pos.mpr (width_pos _))) k
  choose t p q using ex
  choose j u v using q
  have l : Tendsto (fun n => (j n:ℝ)/width (4*t n)) atTop (𝓝 0) := by
    apply squeeze_zero _ _ (width_top.const_div_atTop 1)
    · exact fun n => div_nonneg (by positivity) (width_pos _).le
    exact fun n => (div_le_iff₀ (width_pos _)).mpr (u n)
  have a := early_dyadic (tendsto_atTop_mono (f:=id) p tendsto_id) l
  have g := le_of_tendsto a (Eventually.of_forall fun n => (v n).le)
  norm_num at g

theorem raised_sublinear (p : ∀ᶠ n in atTop, 1≤b n)
    (r : Tendsto (fun n : ℕ => log (b n)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => raised n (8*n) (b n)) atTop (𝓝 1) := by
  apply raised_total p
  have f := width_top.comp eight_top
  have h := f.atTop_add (f.const_div_atTop (-1))
  have v := (r.const_sub (4*speed)).div_const 8
  have a := speed_pos
  rw [sub_zero] at v
  apply (v.pos_mul_atTop (by positivity) h).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n t
  simp only [Function.comp_apply]
  have w := width_pos (8*n)
  have d := width_sq (8*n)
  push_cast at d ⊢
  field_simp
  linear_combination (4*speed*n-log (b n))*d

theorem factor_split (p : ∀ᶠ n in atTop, 1≤b n)
    (r : Tendsto (fun n : ℕ => log (b n)/(n:ℝ)) atTop (𝓝 0)) :
    (Tendsto (fun n => log (b n)/width (4*n)) atTop (𝓝 0) →
      Tendsto (fun n => raised n (4*n) (b n)) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n => b n*(later (b n) n).card/(large n).card) atTop (𝓝 (1/2))) ∧
    (Tendsto (fun n => log (b n)/width (4*n)) atTop atTop →
      Tendsto (fun n => raised n (4*n) (b n)) atTop (𝓝 0) ∧
      Tendsto (fun n => b n*(later (b n) n).card/(large n).card) atTop (𝓝 1)) := by
  have e := p.mono (fun _ h => zero_lt_one.trans_le h)
  have a := raised_sublinear p r
  constructor
  · intro v
    have g := raised_early e v binomial_midpoint
    refine ⟨g,?_⟩
    have s := raised_later a g
    norm_num at s ⊢
    exact s
  intro v
  have g := raised_far e v
  exact ⟨g,by simpa using raised_later a g⟩

end CollatzAnalysis.Table
