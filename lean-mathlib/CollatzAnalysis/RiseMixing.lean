import CollatzAnalysis.FiniteLaw

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# The number of rises modulo a fixed period

Averaging over one more letter replaces each entry of a circular
list by a weighted average with its neighbour. The total stays put.
The sum of squares drops by a positive multiple of the sum of
squared neighbour differences. It is bounded below, so all those
differences vanish in the limit.
-/

variable {z : ℝ} {P : ℕ} {g : ℕ → ℝ}

def walk (hz : 0 < z) (g : ℕ → ℝ) (n j : ℕ) :=
  (draw hz n).mean fun w => g (j+ones w)

theorem walk_period (hz : 0 < z) (per : ∀ j, g (j+P) = g j) (n j : ℕ) :
    walk hz g n (j+P) = walk hz g n j := by
  apply Law.cong
  intro w _
  rw [add_right_comm,per]

theorem cycle_shift (per : ∀ j, g (j+P) = g j) (m : ℕ) :
    ∑ j ∈ range P, g (m+j) = ∑ j ∈ range P, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := sum_range_succ' (fun j => g (m+j)) P
    rw [sum_range_succ,ih,per,add_zero] at e
    simp only [add_comm (m+1),← add_assoc,add_comm _ m]
    simpa only [← add_assoc] using (add_right_cancel e).symm

theorem walk_sum (hz : 0 < z) (per : ∀ j, g (j+P) = g j) (n : ℕ) :
    ∑ j ∈ range P, walk hz g n j = ∑ j ∈ range P, g j := by
  unfold walk
  rw [← Law.sum]
  apply Eq.trans _ (Law.const (draw hz n) _)
  exact Law.cong _ fun w _ => by simpa only [add_comm (ones w)] using cycle_shift per (ones w)

theorem walk_step (hz : 0 < z) (g : ℕ → ℝ) (n j : ℕ) :
    walk hz g (n+1) j = (walk hz g n j + z * walk hz g n (j+1))/(1+z) := by
  unfold walk
  rw [draw_step]
  simp only [ones_rise,ones_fall,add_assoc,add_comm 1]

def energy (hz : 0 < z) (g : ℕ → ℝ) (P n : ℕ) :=
  ∑ j ∈ range P, walk hz g n j ^ 2

theorem energy_drop (hz : 0 < z) (per : ∀ j, g (j+P) = g j) (n : ℕ) :
    energy hz g P n - energy hz g P (n+1) =
      z / (1+z)^2 * ∑ j ∈ range P, (walk hz g n (j+1) - walk hz g n j)^2 := by
  have e := cycle_shift (P:=P) (g:=fun j => walk hz g n j ^ 2)
    (fun j => by rw [walk_period hz per]) 1
  simp only [add_comm 1] at e
  have l (j : ℕ) :
      walk hz g (n+1) j ^ 2 + z/(1+z)^2 * (walk hz g n (j+1) - walk hz g n j)^2 =
      (walk hz g n j ^ 2 + z * walk hz g n (j+1) ^ 2) / (1+z) := by
    rw [walk_step]
    field_simp
    ring
  have h := sum_congr (s₁:=range P) rfl (fun j _ => l j)
  simp only [sum_add_distrib,← mul_sum,← sum_div,e] at h
  unfold energy
  rw [eq_comm,eq_sub_iff_add_eq,add_comm,h]
  field_simp

theorem neighbour_limit (hz : 0 < z) (per : ∀ j, g (j+P) = g j)
    {j : ℕ} (hj : j < P) :
    Tendsto (fun n => walk hz g n (j+1) - walk hz g n j) atTop (𝓝 0) := by
  have dec : Antitone (energy hz g P) := by
    apply antitone_nat_of_succ_le
    intro n
    apply sub_nonneg.mp
    rw [energy_drop hz per]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have lo : BddBelow (Set.range (energy hz g P)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h := tendsto_atTop_ciInf dec lo
  have h' := (h.sub ((tendsto_add_atTop_iff_nat 1).mpr h)).div_const (z/(1+z)^2)
  rw [sub_self,zero_div] at h'
  have k : Tendsto (fun n => (walk hz g n (j+1) - walk hz g n j)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => sq_nonneg _)
    intro n
    simp only [energy_drop hz per,mul_div_cancel_left₀ _ (by positivity : z/(1+z)^2≠0)]
    exact single_le_sum (f:=fun i => (walk hz g n (i+1)-walk hz g n i)^2)
      (fun i _ => sq_nonneg _) (mem_range.mpr hj)
  have v := k.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at v
  have lo' := v.neg
  rw [neg_zero] at lo'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo' v
    (fun _ => neg_abs_le _) (fun _ => le_abs_self _)

theorem walk_diff (hz : 0 < z) (per : ∀ j, g (j+P) = g j)
    {j : ℕ} (hj : j < P) :
    Tendsto (fun n => walk hz g n j - walk hz g n 0) atTop (𝓝 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have v := (neighbour_limit hz per (Nat.lt_of_succ_lt hj)).add (ih (by omega))
    simpa only [sub_add_sub_cancel,zero_add] using v

theorem rise_limit (hz : 0 < z) (hp : 0 < P) (per : ∀ j, g (j+P) = g j) :
    Tendsto (fun n => (draw hz n).mean fun w => g (ones w)) atTop
      (𝓝 ((∑ j ∈ range P, g j) / (P:ℝ))) := by
  have h := tendsto_finsetSum (f:=fun j n => walk hz g n j - walk hz g n 0)
    (a:=fun _ => 0) (range P) fun j hj => walk_diff hz per (mem_range.mp hj)
  simp only [sum_sub_distrib,walk_sum hz per,sum_const,card_range,nsmul_eq_mul,mul_zero] at h
  have e := (tendsto_const_nhds (x:=∑ j ∈ range P, g j) |>.sub h).div_const (P:ℝ)
  simpa only [sub_zero,sub_sub_cancel,mul_div_cancel_left₀ _ (by positivity : (P:ℝ)≠0),
    walk,zero_add] using e

theorem shifted_rise_limit (hz : 0 < z) (hp : 0 < P)
    (per : ∀ j, g (j+P) = g j) (j : ℕ) :
    Tendsto (fun n => walk hz g n j) atTop
      (𝓝 ((∑ i ∈ range P, g i) / (P:ℝ))) := by
  have h := rise_limit hz hp (g:=fun i => g (j+i)) (fun i => by rw [← add_assoc,per])
  rwa [cycle_shift per] at h

end

end CollatzAnalysis.Mixing
