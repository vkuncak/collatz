import CollatzAnalysis.StreamSoloBlock

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology Real
open scoped Classical
noncomputable section
open Obdd

/-!
# Matching rates for two very different tests

Use natural logarithms. On every block $[A2^n,(A+1)2^n)$
with $A\ge1$, there are at most $\exp(Hn)$ starts which have
not dropped by $n$. Given any $a<H$, we can keep at least
$\exp(an)$ starts tested against every competitor through
$n+\lfloor n/D\rfloor$ for an appropriate $D>0$. The lower
bound even holds for one common set of low addresses,
simultaneously in all such blocks.
-/

theorem heavy_weight {w : Word} (h : heavy w) :
    exp (-wordEntropy)^w.length ≤ wt edgeOdds w := by
  have u := edge_properties.1
  have l := lg_le (Nat.two_pow_pos _) h
  rw [lg_pow,lg_pow,lg_two,mul_one] at l
  have r : (w.length:ℝ)/kappa ≤ ones w :=
    (div_le_iff₀ (by linarith [kappa_strict.1])).mpr l
  have b := mul_le_mul_of_nonneg_right r (log_pos u).le
  rw [wt_exp (by linarith : 0<edgeOdds),← exp_natCast_mul,exp_le_exp,wordEntropy,wordPrice]
  rw [div_eq_mul_inv] at b
  rw [one_div]
  linarith only [b]

theorem heavy_upper (n : ℕ) :
    ((pool heavy n).card:ℝ)≤exp wordEntropy^n := by
  have v : ((pool heavy n).card:ℝ)*exp (-wordEntropy)^n≤mass edgeOdds heavy n := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro w hw
    obtain ⟨l,h⟩ := mem_pool.mp hw
    exact l ▸ heavy_weight h
  have g := v.trans (mass_le_one (by linarith [edge_properties.1] : 0<edgeOdds) _ _)
  rwa [exp_neg,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at g

theorem common_residues {a : ℝ} (h : a<wordEntropy) :
    ∃ D : ℕ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, exp a^n ≤ (S.card:ℝ) ∧
      ∀ r∈S, r<2^n ∧ ∀ A : ℕ, 0<A → Solo (n+n/D) (r+2^n*A) := by
  obtain ⟨D,p,g⟩ := many_tails h
  refine ⟨D,p,?_⟩
  filter_upwards [eventually_ge_atTop 1024,g] with n large hn
  refine ⟨forced n (n/D),?_,fun _ e => all_blocks large (Nat.div_le_self ..) e⟩
  rwa [forced_card]

theorem two_tests {a : ℝ} (h : a<wordEntropy) :
    ∃ D : ℕ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ A t : ℕ, 0<A → n≤t → t≤n+n/D →
      exp a^n ≤ ((blockRows n A (Solo t)).card:ℝ) ∧
      (blockRows n A (Solo t)).card ≤
        (blockRows n A (fun x => ¬Coverage.Drops n x)).card ∧
      ((blockRows n A (fun x => ¬Coverage.Drops n x)).card:ℝ) ≤ exp wordEntropy^n := by
  obtain ⟨D,p,g⟩ := many_tails h
  refine ⟨D,p,?_⟩
  filter_upwards [eventually_ge_atTop 1024,g] with n large hn
  intro A t b l u
  rw [← forced_card] at hn
  refine ⟨hn.trans (Nat.cast_le.mpr (lower_block large (Nat.div_le_self ..) u b)),?_,
    (Nat.cast_le.mpr (upper_block b n)).trans (heavy_upper n)⟩
  apply card_le_card
  intro x hx
  obtain ⟨j,k,e⟩ := in_block.mp hx
  exact in_block.mpr ⟨j,k,(e.earlier l).no_drop⟩

end
end CollatzAnalysis.Survival
