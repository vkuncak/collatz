import CollatzAnalysis.StreamBandOdds

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# From mass to cardinality, uniformly in the allowance

A set contained in the passing cells with a fixed positive
mass must contain many representatives. Divide the count
by the number of extra ternary addresses. This is useful
also when only some of the passing representatives have
an additional property.
-/

variable {z q b a c : ℝ} {d r : ℕ} {S : Finset ℕ}

theorem measured_le (p : 0<z) (u : S⊆cells d r) :
    measured z d r S≤quota z d r :=
  sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => (coin_pos p ..).le)

theorem split_quota (hz : 1<z) (l : z<q) (b : ℝ) (u : S⊆cells d r) :
    measured z d r S ≤ S.card/3^r * exp (-wordPrice b z)^d +
      exp (wordPrice b q-wordPrice b z)^d := by
  have h : 0<q := by linarith
  calc
    _ ≤ ∑ x ∈ S, (exp (-wordPrice b z)^d/3^r +
        exp (wordPrice b q-wordPrice b z)^d * coin q d r x) :=
      sum_le_sum fun _ _ => coin_bound hz l b ..
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      exact add_le_add (by exact le_of_eq (by ring))
        (mul_le_of_le_one_right (by positivity) ((measured_le h u).trans (quota_le_one h ..)))

theorem many_cells (hz : 1<z) (l : z<q)
    (g : wordPrice b q<wordPrice b z) (e : a<wordPrice b z) (p : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∀ r, ∀ S ⊆ cells n r, c≤measured z n r S →
      exp a^n≤(S.card:ℝ)/3^r := by
  have small (d : ℝ) (h : d<wordPrice b z) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (exp_pos (d-wordPrice b z)).le (exp_lt_one_iff.mpr (by linarith))
  have both := (small a e).add (small _ g)
  rw [add_zero] at both
  filter_upwards [both.eventually (gt_mem_nhds p)] with n h
  intro r T ht big
  apply le_of_not_gt
  intro t
  have v := (big.trans (split_quota hz l b ht)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right t.le
       (show 0≤exp (-wordPrice b z)^n by positivity)) _)
  rw [← mul_pow,← exp_add,← sub_eq_add_neg] at v
  exact not_lt_of_ge v h

theorem upper_cells (d r : ℕ) :
    ((cells d r).card:ℝ)/3^r≤exp wordEntropy^d := by
  have u := edge_properties.1
  have s : 0<edgeOdds := by linarith
  have h : ((cells d r).card:ℝ)*(exp (-wordEntropy)^d/3^r)≤quota edgeOdds d r := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨w,rfl,e⟩ := path_word x d
    have ok : Live w := (live_iff e).mpr (ordinary (mem_cells.mp hx).2)
    have up := div_le_div_of_nonneg_right (heavy_weight (w:=w) ok.bound) (by positivity : (0:ℝ)≤3^r)
    simpa only [coin,path_count e,wt,div_div] using up
  have k := h.trans (quota_le_one s ..)
  rw [exp_neg,inv_pow] at k
  have v : (↑(cells d r).card/3^r)/exp wordEntropy^d≤1 := by
    convert k using 1
    ring
  rwa [div_le_iff₀ (by positivity),one_mul] at v

theorem uniform_rate (h : a<wordEntropy) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, exp a^n≤((cells n r).card:ℝ)/3^r ∧
      ((cells n r).card:ℝ)/3^r≤exp wordEntropy^n := by
  obtain ⟨z,b,q,c,p,l,g,e,_,v,w⟩ := quota_prices h
  filter_upwards [many_cells p l g e v] with n s
  exact fun r => ⟨s r _ (Finset.Subset.refl _) (w n r), upper_cells ..⟩

end

end CollatzAnalysis.Extra
