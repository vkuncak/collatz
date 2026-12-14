import CollatzAnalysis.ProfileAverage

/-!
# How many destinations can lie very high?

Fix a height $s$ measured in multiples of the starting
interval. Each inverse tree contributes the positive part
of $U_t(y)-s$. Call the average $E_t(s)$. For example the
total number of destinations per start at an aligned cutoff
is $1+E_t(1)$.

For $s\ge1$ the empty path has no excess. The maximum of
the two remaining contributions is bounded by their sum.
The previous averaging lemma turns this into
$$
 E_{t+1}(s)\le\tfrac12 E_t(2s)+\tfrac12 E_t(2s/3).
$$
The factor on the second branch is $3/2$ times $1/3$.
The test function $1/s$ exactly satisfies the equality.
The only issue with an induction is that $2s/3$ may be
less than one. Every multiplier is at least one after taking
the maximum with the empty path. So below one the answer is
linear and we can use the tangent bound $2-s\le1/s$.
-/

namespace CollatzAnalysis.Visits

open Collatz Collatz.FirstRows Filter Topology

noncomputable def excess (t : ℕ) (s : ℝ) :=
  average t (fun y => max (U t y - s) 0)

theorem excess_base {s : ℝ} (h : s≤1) (t : ℕ) :
    excess t s + s = whole.coeff t := by
  rw [excess,mean,← average_const t s,← average_add]
  apply congrArg (average t)
  funext i
  rw [average_const,max_eq_left (sub_nonneg.mpr (h.trans (one_le_U _ _))),sub_add_cancel]

theorem excess_nonneg (t : ℕ) (s : ℝ) : 0 ≤ excess t s := by
  exact (average_const t 0).symm.le.trans (average_le (fun _ => le_max_right _ _))

theorem excess_coeff (t : ℕ) {s : ℝ} (h : 0≤s) : excess t s ≤ whole.coeff t := by
  rw [mean,excess]
  exact average_le (fun y => max_le (sub_le_self _ h) (le_trans zero_le_one (one_le_U _ _)))

theorem excess_step {s : ℝ} (h : 1≤s) (t : ℕ) :
    excess (t+1) s ≤ excess t (2*s)/2 + excess t (2*s/3)/2 := by
  let f := fun a => (1:ℝ)/2 * max (a-2*s) 0
  let g := fun a => (3:ℝ)/2 * max (a-2*s/3) 0
  have bound (y : ℕ) :
      max (U (t+1) y-s) 0 ≤
        f (U t (2*y)) + (if y%3=2 then g (U t (prior y)) else 0) := by
    have fe : 0 ≤ f (U t (2*y)) := by unfold f; positivity
    have ge : 0 ≤ g (U t (prior y)) := by unfold g; positivity
    have fl : U t (2*y)/2-s ≤ f (U t (2*y)) := by
      unfold f
      linarith only [le_max_left (U t (2*y)-2*s) 0]
    have gl : 3*U t (prior y)/2-s ≤ g (U t (prior y)) := by
      unfold g
      linarith only [le_max_left (U t (prior y)-2*s/3) 0]
    rw [U_step]
    split <;> simp only [max_le_iff,sub_le_iff_le_add] <;> constructor
    all_goals first | linarith only [h,fe,ge,fl,gl] | (refine ⟨?_,?_,?_⟩ <;> linarith)
  apply le_trans (average_le (t:=t+1) bound)
  rw [average_add,average_even t f,average_odd t g]
  unfold f g excess
  rw [average_scale,average_scale]
  exact le_of_eq (by ring)

private theorem below_one {t : ℕ} (u : excess t 1 ≤ 1) {s : ℝ} (pos : 0<s) (le : s≤1) :
    excess t s ≤ 1/s := by
  have h : excess t s ≤ 2-s := by
    linarith only [u,excess_base le t,excess_base (le_refl (1:ℝ)) t]
  apply h.trans
  rw [le_div_iff₀ pos]
  nlinarith [sq_nonneg (s-1)]

theorem excess_bound (t : ℕ) {s : ℝ} (pos : 0<s) : excess t s ≤ 1/s := by
  induction t generalizing s with
  | zero =>
    rcases le_total s 1 with h|h
    · apply below_one _ pos h
      simp [excess,average,U,profile]
    simp [excess,average,U,profile,max_eq_right (sub_nonpos.mpr h),pos.le]
  | succ t ih =>
    have hi (z : ℝ) (ge : 1≤z) : excess (t+1) z ≤ 1/z := by
      have p : 0<z := lt_of_lt_of_le zero_lt_one ge
      apply le_trans (excess_step ge t)
      calc
        _ ≤ (1/(2*z))/2 + (1/(2*z/3))/2 := by gcongr <;> apply ih <;> positivity
        _ = _ := by field_simp; ring
    rcases le_total s 1 with le|ge
    · exact below_one (by simpa using hi 1 (le_refl _)) pos le
    exact hi s ge

/-!
## Passing to the height distribution

`Visits.E` is the supremum over the time horizon. We use a
real height here so that the comparison can be iterated at
any scale. At rational heights, `Visits.height_difference`
identifies it with the difference of the two counting limits.
-/

noncomputable def E (s : ℝ) := ⨆ t, excess t s

theorem excess_mono (s : ℝ) : Monotone (fun t => excess t s) :=
  average_increasing (f:=fun x => max (x-s) 0)
    (fun _ _ h => max_le_max (sub_le_sub_right h _) le_rfl)

theorem excess_limit {s : ℝ} (pos : 0≤s) :
    Tendsto (fun t => excess t s) atTop (𝓝 (E s)) := by
  apply tendsto_atTop_ciSup (excess_mono s)
  refine ⟨whole.limit,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (excess_coeff t pos).trans (whole.coeff_le _)

theorem E_bounds {s : ℝ} (pos : 0<s) : 0 ≤ E s ∧ E s ≤ 1/s :=
  ⟨ge_of_tendsto' (excess_limit pos.le) (fun t => excess_nonneg t s),
    ciSup_le (fun t => excess_bound t pos)⟩

theorem E_step {s : ℝ} (h : 1≤s) :
    E s ≤ E (2*s)/2 + E (2*s/3)/2 := by
  have p : 0<s := lt_of_lt_of_le zero_lt_one h
  have a := (excess_limit p.le).comp (tendsto_add_atTop_nat 1)
  have b := (excess_limit (by positivity : 0≤2*s)).div_const 2
  have c := (excess_limit (by positivity : 0≤2*s/3)).div_const 2
  exact le_of_tendsto_of_tendsto' a (b.add c) (fun t => excess_step h t)

theorem height_difference (a b : ℕ) (p : 0<b) :
    E ((a:ℝ)/b) = whole.limit - (height a b p).limit := by
  have e (t : ℕ) : excess t ((a:ℝ)/b) = whole.coeff t - (height a b p).coeff t := by
    rw [eq_sub_iff_add_eq,excess,clipped_mean,mean,← average_add]
    apply congrArg (average t)
    funext y
    rcases le_total (U t y) ((a:ℝ)/b) with lt|le
    · rw [min_eq_left lt,max_eq_right (sub_nonpos.mpr lt),zero_add]
    rw [min_eq_right le,max_eq_left (sub_nonneg.mpr le),sub_add_cancel]
  apply tendsto_nhds_unique (excess_limit (by positivity : 0≤(a:ℝ)/b))
  simp_rw [e]
  exact whole.coeff_tendsto.sub (height a b p).coeff_tendsto

theorem constant_bound : 3/2 < whole.limit ∧ whole.limit ≤ 2 := by
  refine ⟨half_more,ciSup_le fun t => ?_⟩
  have h := excess_bound t (by norm_num : (0:ℝ)<1)
  linarith only [h,excess_base (le_refl (1:ℝ)) t]

end CollatzAnalysis.Visits
