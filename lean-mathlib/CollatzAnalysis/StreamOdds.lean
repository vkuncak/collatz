import CollatzAnalysis.StreamLinearTails

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology Real
open scoped Classical
noncomputable section

/-!
# From biased mass to an unweighted count

A word with $h$ rises in length $n$ has mass
$z^h/(1+z)^n$. For odds $z>1$ and $h\le bn$ this
is at most $\exp(-n L(b,z))$ where
$L(b,z)=\log(1+z)-b\log z$. Above the cut compare
with larger odds $q$. All words in that tail together
have mass at most $\exp(n(L(b,q)-L(b,z)))$.

Choose $b$ slightly above $z/(1+z)$. The derivative
in $z$ is then negative, so a suitable $q$ makes this
second term decay exponentially. This argument allows a
different set of words to be tested at each length.
-/

def wordPrice (b z : ℝ) := log (1+z) - b*log z

theorem lower_price {z b : ℝ} (hz : 0<z) (h : riseChance z<b) :
    ∃ q, z<q ∧ wordPrice b q < wordPrice b z := by
  have d : HasDerivAt (wordPrice b) (1/(1+z)-b*(1/z)) z := by
    have p := ((hasDerivAt_id' z).const_add 1).log (show 1+z≠0 by positivity)
    have r := (hasDerivAt_id' z).log hz.ne'
    exact p.sub (r.const_mul b)
  have neg : 1/(1+z)-b*(1/z)<0 := by
    rw [riseChance,div_lt_iff₀ (by positivity)] at h
    field_simp
    linarith
  have g : ∀ᶠ q : ℝ in 𝓝[>] z, slope (wordPrice b) z q < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp d).mono_left (nhdsGT_le_nhdsNE z)).eventually
      (gt_mem_nhds neg)
  have f : ∀ᶠ q : ℝ in 𝓝[>] z, z<q := self_mem_nhdsWithin
  obtain ⟨q,a,p⟩ := (f.and g).exists
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr a)] at p
  exact ⟨q,a,by linarith⟩

theorem wt_exp {z : ℝ} (hz : 0<z) (w : Word) :
    wt z w = exp ((ones w:ℝ)*log z - w.length*log (1+z)) := by
  rw [exp_sub,exp_natCast_mul,exp_natCast_mul,exp_log hz,exp_log (by positivity),wt]

theorem split_wt {z q : ℝ} (hz : 1<z) (l : z<q) (b : ℝ) (w : Word) :
    wt z w ≤ exp (-wordPrice b z)^w.length +
      exp (wordPrice b q-wordPrice b z)^w.length * wt q w := by
  have p : 0<z := by linarith
  have u := p.trans l
  rw [wt_exp p,wt_exp u,← exp_natCast_mul,← exp_natCast_mul,← exp_add]
  rcases le_total (ones w:ℝ) (b*w.length) with t|t
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [exp_le_exp,wordPrice]
    linarith only [mul_le_mul_of_nonneg_right t (log_pos hz).le]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [exp_le_exp,wordPrice,wordPrice]
  linarith only [mul_le_mul_of_nonneg_right t (sub_pos.mpr (log_lt_log p l)).le]

theorem split_mass {z q : ℝ} (hz : 1<z) (l : z<q) (b : ℝ) (P : Word → Prop) (n : ℕ) :
    mass z P n ≤ (pool P n).card * exp (-wordPrice b z)^n + exp (wordPrice b q-wordPrice b z)^n := by
  have u : 0<q := by linarith
  calc
    _ ≤ ∑ w ∈ pool P n, (exp (-wordPrice b z)^n +
        exp (wordPrice b q-wordPrice b z)^n * wt q w) := by
      apply sum_le_sum
      intro w hw
      simpa only [(mem_pool.mp hw).1] using split_wt hz l b w
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      exact add_le_add_right
        (mul_le_of_le_one_right (by positivity) (mass_le_one u P n)) _

end
end CollatzAnalysis.Survival
