import CollatzAnalysis.GeometricTail

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Mixing

/-!
# What can be certified for every continuation?

A prefix-closed test $P$ loses some probability mass between
lengths $n$ and $n+m$. A successful word with even one
bad continuation of length $m$ accounts for at least
$(1+z)^{-m}$ of its own mass in that decrease, for odds
$z\ge1$. This bounds the mass of prefixes that are still
vulnerable. The estimate applies to an arbitrary tree of
words, with no independence requirement on the test.
-/

def AllTails (P : Word → Prop) (m : ℕ) (u : Word) :=
  P u ∧ ∀ v : Word, v.length=m → P (u++v)

variable {P : Word → Prop} {z : ℝ}

theorem lost_branch (closed : PrefixClosed P) (hz : 0<z) (lo : 1≤z)
    (u : Word) (m : ℕ) :
    flag P u - flag (AllTails P m) u ≤
      (1+z)^m * (flag P u-(draw hz m).mean fun v => flag P (u++v)) := by
  have main : 0≤flag P u-(draw hz m).mean fun v => flag P (u++v) := by
    apply sub_nonneg.mpr
    apply Law.le
    intro v _
    unfold flag
    split
    · rename_i h
      simp [closed h]
    split <;> norm_num
  by_cases h : P u ∧ ¬AllTails P m u
  · obtain ⟨p,bad⟩ := h
    obtain ⟨v,hv,miss⟩ : ∃ v : Word, v.length=m ∧ ¬P (u++v) := by
      by_contra! no
      exact bad ⟨p,no⟩
    have less : 1/(1+z)^m ≤ flag P u-(draw hz m).mean fun v => flag P (u++v) := by
      conv => rhs; lhs; rw [← (draw hz m).const (flag P u)]
      rw [← Law.sub,Law.mean]
      apply le_trans _ (single_le_sum (f:=fun w => (draw hz m).mass w *
        (flag P u-flag P (u++w))) (fun w _ => ?_) (show v∈(draw hz m).support
          from mem_words.mpr hv))
      · simp only [flag,ite_eq_left p,ite_eq_right miss,sub_zero,mul_one,draw]
        exact div_le_div_of_nonneg_right (one_le_pow₀ lo) (by positivity)
      · apply mul_nonneg ((draw hz m).nonneg _)
        simp only [flag,ite_eq_left p]
        split <;> norm_num
    rw [flag,ite_eq_left p,flag,ite_eq_right bad,sub_zero]
    rw [flag,ite_eq_left p] at less
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp less
  apply le_trans _ (mul_nonneg (by positivity) main)
  by_cases p : P u
  · have a : AllTails P m u := Classical.byContradiction fun b => h ⟨p,b⟩
    simp [flag,p,a]
  simp [flag,p,AllTails]

theorem tails_mass (closed : PrefixClosed P) (hz : 0<z) (lo : 1≤z) (n m : ℕ) :
    mass z P n - mass z (AllTails P m) n ≤
      (1+z)^m * (mass z P n-mass z P (n+m)) := by
  simp_rw [mass_mean hz]
  rw [draw_split hz n m,← Law.sub,← Law.sub,← Law.lmul]
  exact Law.mono _ fun u _ => lost_branch closed hz lo u m

end
end CollatzAnalysis.Survival
