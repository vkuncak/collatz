import CollatzAnalysis.StreamOdds

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology Real
open scoped Classical
noncomputable section

open Multiplier

/-!
# The critical rate

Write $\kappa=\log_2 3$ and put $\alpha=1/\kappa$.
The critical odds are $\alpha/(1-\alpha)$.
We use natural logarithms, so the exponential rate is
$H=\log(1+z)-\alpha\log z$ at those odds. In bits the
rate is $H/\log 2=H_2(\alpha)$.

For each $a<H$, slightly increase the odds and take a cut
slightly above the new mean. The positive mass from
`linear_tails` gives at least $\exp(an)$ prefixes of
length $n$ with a linearly long unrestricted continuation.
The denominator $D$ for that length can depend on $a$.
-/

def edgeOdds := 1/(kappa-1)

def wordEntropy := wordPrice (1/kappa) edgeOdds

theorem edge_properties : 1<edgeOdds ∧ riseChance edgeOdds=1/kappa := by
  have u : 0<kappa-1 := by linarith [kappa_strict.1]
  have p : 0<kappa := by linarith
  have v : 0<edgeOdds := one_div_pos.mpr u
  constructor
  · rw [edgeOdds,lt_div_iff₀ u]
    linarith [kappa_strict.2]
  rw [riseChance,div_eq_div_iff (by positivity) p.ne',edgeOdds]
  field_simp
  ring

theorem close_prices {a : ℝ} (ha : a<wordEntropy) :
    ∃ z b q, 1<z ∧ 0<drift z ∧ z<q ∧ wordPrice b q<wordPrice b z ∧ a<wordPrice b z := by
  have hz := edge_properties.1
  have p : 0<edgeOdds := by linarith
  have u : ContinuousAt (fun z => wordPrice (riseChance z) z) edgeOdds := by
    unfold wordPrice riseChance
    fun_prop (disch := positivity)
  rw [wordEntropy,← edge_properties.2] at ha
  have e : ∀ᶠ z in 𝓝[>] edgeOdds, edgeOdds<z := self_mem_nhdsWithin
  obtain ⟨z,g,h⟩ := (e.and
    (eventually_nhdsWithin_of_eventually_nhds (u.eventually (lt_mem_nhds ha)))).exists
  have z0 := p.trans g
  have d : 0<drift z := by
    rw [drift_eq z0,lt_div_iff₀ (by positivity)]
    rw [edgeOdds,div_lt_iff₀ (show 0<kappa-1 by linarith [kappa_strict.1])] at g
    linarith
  have w : ContinuousAt (fun b => wordPrice b z) (riseChance z) := by unfold wordPrice; fun_prop
  have f : ∀ᶠ b in 𝓝[>] riseChance z, riseChance z<b := self_mem_nhdsWithin
  obtain ⟨b,l,r⟩ := (f.and
    (eventually_nhdsWithin_of_eventually_nhds (w.eventually (lt_mem_nhds h)))).exists
  obtain ⟨q,i,j⟩ := lower_price z0 l
  exact ⟨z,b,q,hz.trans g,d,i,j,r⟩

theorem mass_implies_count {a b c z q : ℝ} (hz : 1<z) (l : z<q)
    (g : wordPrice b q<wordPrice b z) (e : a<wordPrice b z) (p : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Word → Prop, c≤mass z P n →
      exp a^n≤((pool P n).card:ℝ) := by
  have small (d : ℝ) (h : d<wordPrice b z) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (exp_pos (d-wordPrice b z)).le (exp_lt_one_iff.mpr (by linarith))
  have both := (small a e).add (small _ g)
  rw [add_zero] at both
  filter_upwards [both.eventually (gt_mem_nhds p)] with n h
  intro P big
  apply le_of_not_gt
  intro t
  have r := add_le_add_left (mul_le_mul_of_nonneg_right t.le
    (show 0≤exp (-wordPrice b z)^n by positivity)) (exp (wordPrice b q-wordPrice b z)^n)
  rw [← mul_pow,← exp_add,← sub_eq_add_neg] at r
  exact not_lt_of_ge (big.trans ((split_mass hz l b P n).trans r)) h

theorem many_tails {a : ℝ} (ha : a<wordEntropy) :
    ∃ D : ℕ, 0<D ∧ ∀ᶠ n : ℕ in atTop,
      exp a^n≤((pool (AllTails Live (n/D)) n).card:ℝ) := by
  obtain ⟨z,b,q,l,d,e,m,g⟩ := close_prices ha
  obtain ⟨D,u,c,p,h⟩ := linear_tails l d
  refine ⟨D,u,?_⟩
  filter_upwards [h,mass_implies_count l e m g p] with n hn hq
  exact hq _ hn

end
end CollatzAnalysis.Survival
