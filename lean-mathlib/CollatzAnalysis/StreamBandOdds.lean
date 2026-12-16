import CollatzAnalysis.StreamBudgetBand

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# Selecting a bias in the usable range

Move the odds slightly to the right of the critical
value. There is still positive mass at all dates and
allowances. The cost of moving the odds can be made
arbitrarily small on the exponential scale.
-/

theorem quota_prices {a : ℝ} (ha : a<wordEntropy) :
    ∃ z b q c, 1<z ∧ z<q ∧ wordPrice b q<wordPrice b z ∧ a<wordPrice b z ∧
      0<drift z ∧ 0<c ∧ ∀ d r, c≤quota z d r := by
  obtain ⟨lo,hi⟩ := edge_inside
  have hz := edge_properties.1
  have p : 0<edgeOdds := by linarith
  have u : ContinuousAt (fun z => wordPrice (riseChance z) z) edgeOdds := by
    unfold wordPrice riseChance
    fun_prop (disch := positivity)
  rw [wordEntropy,← edge_properties.2] at ha
  have e : ∀ᶠ z in 𝓝[>] edgeOdds, edgeOdds<z := self_mem_nhdsWithin
  have t : ∀ᶠ z in 𝓝[>] edgeOdds, z<2 := eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hi)
  obtain ⟨z,g,f,h⟩ := (e.and (t.and
    (eventually_nhdsWithin_of_eventually_nhds (u.eventually (lt_mem_nhds ha))))).exists
  have z0 := p.trans g
  have d : 0<drift z := by
    rw [drift_eq z0,lt_div_iff₀ (by positivity)]
    rw [edgeOdds,div_lt_iff₀ (show 0<kappa-1 by linarith [kappa_strict.1])] at g
    linarith
  have w : ContinuousAt (fun b => wordPrice b z) (riseChance z) := by unfold wordPrice; fun_prop
  have next : ∀ᶠ b in 𝓝[>] riseChance z, riseChance z<b := self_mem_nhdsWithin
  obtain ⟨b,l,r⟩ := (next.and
    (eventually_nhdsWithin_of_eventually_nhds (w.eventually (lt_mem_nhds h)))).exists
  obtain ⟨q,i,j⟩ := lower_price z0 l
  obtain ⟨c,hc,v⟩ := all_dates (lo.trans g).le f.le d
  exact ⟨z,b,q,c,hz.trans g,i,j,r,d,hc,v⟩

theorem quota_le_one {z : ℝ} (p : 0<z) (n r : ℕ) : quota z n r≤1 :=
  (trits_down p n (Nat.zero_le r)).trans ((quota_zero z n).trans_le (mass_le_one p Live n))

def measured (z : ℝ) (n r : ℕ) (s : Finset ℕ) := ∑ x ∈ s, coin z n r x

theorem coin_bound {z q : ℝ} (hz : 1<z) (l : z<q) (b : ℝ) (n r x : ℕ) :
    coin z n r x ≤ exp (-wordPrice b z)^n/3^r +
      exp (wordPrice b q-wordPrice b z)^n * coin q n r x := by
  obtain ⟨w,rfl,e⟩ := path_word x n
  have h := div_le_div_of_nonneg_right (split_wt hz l b w) (show (0:ℝ)≤3^r by positivity)
  rw [add_div,mul_div_assoc] at h
  simpa only [coin,path_count e,wt,div_div] using h

end

end CollatzAnalysis.Extra
