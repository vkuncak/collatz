import CollatzAnalysis.ShiftMatrix

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Moving the starting interval by a fixed number of rows

A unit translation removes one product and adds one.
Even at the far edge, a row starting a fixed distance
after 2^n has height at most a fixed multiple of 3^n.
Both edge products disappear on the scale 10^n.
-/

theorem two_edges (n x : ℕ) : Collatz.walk n x ≤ 3^n*(x+1) ∧
    Collatz.walk n (2^n+x) ≤ 3^n*(x+1) := by
  have h := (walk_lift n x 1).1
  rw [mul_one,mul_one,add_comm x] at h
  rw [h,mul_add,mul_one]
  exact ⟨(crude n x).trans (Nat.le_add_right _ _),add_le_add (crude n x) (power_bound n x)⟩

theorem product_small (d i : ℕ) (r : ℕ → ℕ)
    (p : ∀ n x, Collatz.walk n (r n + x) ≤ 3^n*(x+1)) :
    Tendsto (fun n => productHeight d n (r n + i)) atTop (𝓝 0) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤9/10)
    (by norm_num)).mul_const (((i:ℝ)+1)*(i+d+1))
  rw [zero_mul] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact Eventually.of_forall fun n => by unfold productHeight; positivity
  apply Eventually.of_forall
  intro n
  rw [productHeight,Nat.add_assoc,div_pow,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.mul_le_mul (p n i) (p n (i+d))).trans_eq
    (show 3^n*(i+1)*(3^n*(i+d+1)) = 9^n*((i+1)*(i+d+1)) by
      rw [show 9^n = 3^n*3^n by rw [← mul_pow]; rfl]
      ring)

def move (g : ℕ → ℕ → ℝ) (i n : ℕ) :=
  ∑ x ∈ range (2^n), g n (x+i)

theorem move_step (g : ℕ → ℕ → ℝ) (i n : ℕ) :
    move g (i+1) n = move g i n + g n (2^n+i) - g n i := by
  have t := sum_range_succ' (fun x => g n (x+i)) (2^n)
  rw [sum_range_succ,zero_add] at t
  simp only [Nat.add_right_comm _ 1 i,Nat.add_assoc] at t
  exact eq_sub_of_add_eq t.symm

theorem move_limit {g : ℕ → ℕ → ℝ} {z : ℝ} (d i : ℕ)
    (q : ∀ n x, 0 ≤ g n x ∧ g n x ≤ productHeight d n x)
    (h : Tendsto (move g 0) atTop (𝓝 z)) : Tendsto (move g i) atTop (𝓝 z) := by
  have edge (a : ℕ) (r : ℕ → ℕ) (p : ∀ n x, Collatz.walk n (r n+x) ≤ 3^n*(x+1)) :
      Tendsto (fun n => g n (r n+a)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (product_small d a r p)
      (fun n => (q n _).1) (fun n => (q n _).2)
  induction i with
  | zero => exact h
  | succ i ih =>
    have t := edge i (fun _ => 0) (fun n x => by simpa using (two_edges n x).1)
    simp only [zero_add] at t
    have s := (ih.add (edge i (fun n => 2^n) (fun n x => (two_edges n x).2))).sub t
    rw [add_zero,sub_zero] at s
    exact s.congr fun n => (move_step g i n).symm

theorem moved_limit (i d : ℕ) :
    Tendsto (move (productHeight d) i) atTop (𝓝 (rho d * (1/3:ℝ))) := by
  apply move_limit d i (fun n x => ⟨by unfold productHeight; positivity,le_rfl⟩)
  exact (cross_limit d).congr fun n => by simp only [move,cross,add_zero]

def entry (i j n : ℕ) := ∑ x ∈ range (2^n),
  (Collatz.walk n (x+i):ℝ)*Collatz.walk n (x+j)/10^n

theorem entry_limit (i j : ℕ) :
    Tendsto (entry i j) atTop (𝓝 (rho (gap i j) * (1/3:ℝ))) := by
  refine (moved_limit (min i j) (gap i j)).congr ?_
  intro n
  unfold move entry productHeight
  apply sum_congr rfl
  intro x _
  rcases le_total i j with p|p
  · rw [min_eq_left p, show x+i+gap i j=x+j by unfold gap; omega]
  rw [min_eq_right p, show x+j+gap i j=x+i by unfold gap; omega, mul_comm]

end

end CollatzAnalysis.Pairs
