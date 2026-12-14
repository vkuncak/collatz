import CollatzAnalysis.CenterTime

/-!
# Every fixed percentile lies a square-root distance from the end

Use the first column where the count at a specified height
reaches a given fraction of its final value. A diagonal choice
of bad observations would violate one of the two clock limits.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

variable {N : ℕ → ℕ} {q : ℝ}

theorem Fits.before_cut (p : Fits N) (a : 0<q) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ m in atTop, ∀ j≤m,
      q ≤ observed (N m) m j → scaledLag m j ≤ C := by
  by_contra! h
  have ex (n : ℕ) : ∃ m, n≤m ∧ ∃ j≤m, q ≤ observed (N m) m j ∧ (n:ℝ)+1 < scaledLag m j :=
    frequently_atTop.mp (h (n+1) (by positivity)) n
  choose t ht u using ex
  choose i e l r using u
  have top := tendsto_atTop_mono (f:=id) ht tendsto_id
  have z : Tendsto (fun n => scaledLag (t n) (i n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (r n).le)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  exact a.not_ge (ge_of_tendsto' (p.large_lag top (Eventually.of_forall e) z) l)

theorem Fits.after_cut (p : Fits N) (a : q<1) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ m in atTop, ∀ j≤m,
      scaledLag m j ≤ c → q ≤ observed (N m) m j := by
  by_contra! h
  have ex (n : ℕ) : ∃ m, n≤m ∧ ∃ j≤m, scaledLag m j ≤ 1/width n ∧ observed (N m) m j < q :=
    frequently_atTop.mp (h (1/width n) (one_div_pos.mpr (width_pos _))) n
  choose t ht u using ex
  choose i e l r using u
  have top := tendsto_atTop_mono (f:=id) ht tendsto_id
  have z : Tendsto (fun n => scaledLag (t n) (i n)) atTop (𝓝 0) := by
    apply squeeze_zero _ l (width_top.const_div_atTop 1)
    intro n
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast e n)) (width_pos _).le
  exact a.not_ge (le_of_tendsto (p.negligible_lag top (Eventually.of_forall e) z)
    (Eventually.of_forall fun n => (r n).le))

def FirstFraction (M t j : ℕ) (q : ℝ) : Prop :=
  j≤t ∧ q≤observed M t j ∧ ∀ i<j, observed M t i < q

theorem first_fraction {M t : ℕ} (h : q≤observed M t t) :
    ∃ j, FirstFraction M t j q := by
  classical
  have ex : ∃ j, q≤observed M t j := ⟨t,h⟩
  exact ⟨Nat.find ex,Nat.find_min' ex h,Nat.find_spec ex,fun _ le => lt_of_not_ge (Nat.find_min ex le)⟩

theorem Fits.percentile (p : Fits N) (a : 0<q) (b : q<1) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ m in atTop,
      (∃ j, FirstFraction (N m) m j q) ∧
      ∀ j, FirstFraction (N m) m j q →
        c*width m ≤ (m:ℝ)-j ∧ (m:ℝ)-j ≤ C*width m := by
  obtain ⟨c,pc,l⟩ := p.after_cut b
  obtain ⟨C,pC,u⟩ := p.before_cut a
  have v : 0<min c 1 / 2 := by positivity
  refine ⟨min c 1/2,C,v,pC,?_⟩
  filter_upwards [l,u,eventually_ge_atTop (1:ℕ),
    width_top.eventually (eventually_ge_atTop (2/c))] with m hl hu pm large
  constructor
  · apply first_fraction
    exact hl m le_rfl (by simpa [scaledLag] using pc.le)
  rintro j ⟨jm,f,s⟩
  refine ⟨?_,(div_le_iff₀ (width_pos _)).mp (hu j jm f)⟩
  cases j with
  | zero =>
    have t : (1:ℝ)≤m := by exact_mod_cast pm
    have w : width m ≤ 2*m := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [width_sq]
      nlinarith
    rw [Nat.cast_zero,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right c 1) (width_pos m).le]
  | succ j =>
    have d := (s j (Nat.lt_succ_self _)).not_ge
    have e : c<scaledLag m j := lt_of_not_ge (fun h => d (hl j (by omega) h))
    have r := (lt_div_iff₀ (width_pos m)).mp e
    have g := (div_le_iff₀ pc).mp large
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left c 1) (width_pos m).le]

theorem median_discovery :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ m in atTop,
      (∃ j, FirstFraction (2^m) m j (1/2)) ∧
      ∀ j, FirstFraction (2^m) m j (1/2) →
        c*width m ≤ (m:ℝ)-j ∧ (m:ℝ)-j ≤ C*width m :=
  dyadic.percentile (by norm_num) (by norm_num)

end CollatzAnalysis.Table
