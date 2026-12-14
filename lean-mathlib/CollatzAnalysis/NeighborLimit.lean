import CollatzAnalysis.QuietCount

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# The two bounds converge to the same number

A first parity disagreement after k costs two fifths of the
incoming product weight. All of its descendants combined can
carry at most the other three fifths. The following calculation
keeps this account without constructing a stopping time.
-/

def charged (d k n x : ℕ) := if Quiet d k n x then 0 else pairMass d n x

def account (d k n x : ℕ) := 3 * pairMass d n x + 2 * charged d k n x

theorem charged_le (d k n x : ℕ) : charged d k n x ≤ pairMass d n x := by
  rw [charged]
  split
  · exact (pair_pos ..).le
  exact le_rfl

theorem account_step {k n : ℕ} (h : k≤n) (d x : ℕ) :
    account d k (n+1) x + account d k (n+1) (x+2^n) ≤ account d k n x := by
  have s := mass_step d n x
  have b := (pair_pos d n x).le
  by_cases m : Same d n x
  · rw [ite_eq_left m,one_mul] at s
    by_cases q : Quiet d k n x
    · simp only [account,charged,quiet_step h,quiet_lift,same_next,m,q,and_self,ite_true]
      linarith
    simp only [account,charged,quiet_step h,quiet_lift,q,false_and,ite_false]
    linarith
  rw [ite_eq_right m] at s
  have r : 0≤charged d k n x := by unfold charged; split <;> first | exact b | exact le_rfl
  unfold account
  linarith [charged_le d k (n+1) x,charged_le d k (n+1) (x+2^n)]

theorem account_le (d : ℕ) {k n : ℕ} (h : k≤n) :
    ∑ x ∈ range (2^n), account d k n x ≤ 3 * upper d k := by
  induction n, h using Nat.le_induction with
  | base =>
    have u (x : ℕ) : Quiet d k k x := fun j a b => by omega
    simp only [account,charged,u,ite_true,mul_zero,add_zero,upper,mul_sum,le_refl]
  | succ n h ih =>
    rw [two_children]
    exact (sum_le_sum (fun x _ => account_step h d x)).trans ih

theorem compare_totals (d : ℕ) {k n : ℕ} (h : k≤n) :
    5 * upper d n ≤ 3 * upper d k + 2 * lower d n + 2 * residueMass d k n := by
  apply le_trans _ (add_le_add (add_le_add (account_le d h) (le_refl _)) (le_refl _))
  unfold upper lower residueMass unresolved
  rw [sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have b := bank_pos d n x
  unfold account charged
  by_cases q : Quiet d k n x
  · by_cases p : Met d k x
    · have g := p.later h
      simp only [q,p,not_true_eq_false,and_false,ite_false,ite_true,bank,g,met_mass g]
      linarith
    simp only [q,p,not_false_eq_true,and_self,ite_true]
    linarith
  simp only [q,ite_false,false_and]
  linarith

def rho (d : ℕ) := ⨅ n, upper d n

theorem upper_pos (d n : ℕ) : 0 ≤ upper d n := sum_nonneg fun _ _ => (pair_pos ..).le

theorem upper_limit (d : ℕ) : Tendsto (upper d) atTop (𝓝 (rho d)) := by
  exact tendsto_atTop_ciInf (upper_anti d) (by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact upper_pos d n)

theorem lower_limit (d : ℕ) : Tendsto (lower d) atTop (𝓝 (rho d)) := by
  have le := tendsto_atTop_ciSup (lower_mono d) (by
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (lower_le d n).trans ((upper_anti d (Nat.zero_le n)).trans_eq (upper_zero d)))
  have h : (⨆ n, lower d n) ≤ rho d :=
    le_of_tendsto_of_tendsto' le (upper_limit d) (lower_le d)
  have g (k : ℕ) : 5*rho d ≤ 3*upper d k + 2*(⨆ n, lower d n) + 2*0 := by
    apply le_of_tendsto_of_tendsto ((upper_limit d).const_mul 5)
      (((le.const_mul 2).const_add (3*upper d k)).add ((residue_small d k).const_mul 2))
    exact (eventually_ge_atTop k).mono fun n hn => compare_totals d hn
  have v := ge_of_tendsto'
    ((((upper_limit d).const_mul 3).add_const (2*(⨆ n, lower d n))).add_const (2*0)) g
  rw [show rho d = ⨆ n, lower d n by linarith]
  exact le

theorem bracket (d n : ℕ) : lower d n ≤ rho d ∧ rho d ≤ smaller d n := by
  refine ⟨ge_of_tendsto (lower_limit d) ((eventually_ge_atTop n).mono fun _ h => lower_mono d h),
    le_of_tendsto (lower_limit d) ?_⟩
  exact (eventually_ge_atTop n).mono fun m h => (lower_smaller d m).trans (smaller_anti d h)

theorem adjacent_bounds : 9/1000 ≤ rho 1 ∧ rho 1 ≤ 16/125 := by
  simpa only [start_interval.1,start_interval.2] using bracket 1 3

end

end CollatzAnalysis.Pairs
