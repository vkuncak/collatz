import CollatzAnalysis.EndpointUniform
import Collatz.PairWeights

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Products of slope factors on the two lifts of a pair

The upper and lower sums use the same normalization. They
bound the probability of a balanced meeting at every later
time, for parity words with rise probability nine tenths.
The smaller of the two row weights gives a sharper upper
bound in the smallest examples.
-/

def weight (n x : ℕ) := (square n x:ℝ)/10^n

def pairMass (d n x : ℕ) := (product d n x:ℝ)/10^n

def bank (d n x : ℕ) := if Met d n x then weight n x else 0

def lower (d n : ℕ) := ∑ x ∈ range (2^n), bank d n x

def upper (d n : ℕ) := ∑ x ∈ range (2^n), pairMass d n x

def smaller (d n : ℕ) := ∑ x ∈ range (2^n), min (weight n x) (weight n (x+d))

theorem weight_pos (n x : ℕ) : 0 < weight n x := by
  unfold weight square
  positivity

theorem pair_pos (d n x : ℕ) : 0 < pairMass d n x := by
  unfold pairMass product scale
  positivity

theorem bank_pos (d n x : ℕ) : 0 ≤ bank d n x := by
  rw [bank]
  split
  · exact (weight_pos ..).le
  exact le_rfl

theorem met_mass {d n x : ℕ} (p : Met d n x) :
    pairMass d n x = weight n x := by
  rw [pairMass,product,weight,square_scale]
  unfold scale
  rw [p.2]

theorem bank_le (d n x : ℕ) : bank d n x ≤ pairMass d n x := by
  unfold bank
  split
  · rename_i p
    exact (met_mass p).ge
  exact (pair_pos ..).le

theorem weight_step (n x : ℕ) :
    weight (n+1) x + weight (n+1) (x+2^n) = weight n x := by
  unfold weight
  rw [← add_div,← Nat.cast_add,square_step,Nat.cast_mul,Nat.cast_ofNat,pow_succ',
    mul_div_mul_left _ _ (by norm_num : (10:ℝ)≠0)]

theorem mass_step (d n x : ℕ) :
    pairMass d (n+1) x + pairMass d (n+1) (x+2^n) =
      (if Same d n x then 1 else (3/5:ℝ)) * pairMass d n x := by
  unfold pairMass
  rw [← add_div,← Nat.cast_add,product_step,pow_succ]
  split <;> push_cast <;> ring

theorem two_children (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (2^(n+1)), f x = ∑ x ∈ range (2^n), (f x+f (x+2^n)) := by
  rw [pow_succ,mul_two,sum_range_add,sum_add_distrib]
  simp only [add_comm (2^n)]

theorem lower_mono (d : ℕ) : Monotone (lower d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [lower,lower,two_children]
  apply sum_le_sum
  intro x _
  by_cases p : Met d n x
  · have q : Met d n (x+2^n) := by simpa only [mul_one] using p.lift 1
    have h : n ≤ n+1 := by omega
    simp only [bank,p.later h,q.later h,p,ite_true,weight_step,le_refl]
  rw [bank,ite_eq_right p]
  exact add_nonneg (bank_pos ..) (bank_pos ..)

theorem upper_anti (d : ℕ) : Antitone (upper d) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [upper,two_children,upper]
  apply sum_le_sum
  intro x _
  rw [mass_step]
  exact mul_le_of_le_one_left (pair_pos ..).le (by split <;> norm_num)

theorem smaller_anti (d : ℕ) : Antitone (smaller d) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [smaller,two_children,smaller]
  apply sum_le_sum
  intro x _
  rw [add_right_comm x (2^n) d]
  apply le_min
  · exact (add_le_add (min_le_left ..) (min_le_left ..)).trans_eq (weight_step ..)
  exact (add_le_add (min_le_right ..) (min_le_right ..)).trans_eq (weight_step ..)

theorem lower_le (d n : ℕ) : lower d n ≤ upper d n := sum_le_sum fun _ _ => bank_le ..

theorem lower_smaller (d n : ℕ) : lower d n ≤ smaller d n := by
  apply sum_le_sum
  intro x _
  rw [bank]
  split
  · rename_i h
    simp [weight,square,h.2]
  exact le_min (weight_pos ..).le (weight_pos ..).le

theorem upper_zero (d : ℕ) : upper d 0 = 1 := by
  simp [upper,pairMass,product,scale,oddCount]

theorem lower_nonneg (d n : ℕ) : 0 ≤ lower d n := sum_nonneg fun _ _ => bank_pos ..

theorem tally_sum (n : ℕ) (f : ℕ → ℕ) : tally n f = ∑ x ∈ range (2^n), f x := by
  have a (k : ℕ) : ∑ x ∈ range k, f x = ((List.range k).map f).sum := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ,ih,sum_range_succ]
  exact (a _).symm

theorem tally_cast (n : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ range (2^n), (f x:ℝ)/10^n) = (tally n f:ℝ)/10^n := by
  rw [← sum_div,← Nat.cast_sum,tally_sum]

theorem start_interval : lower 1 3 = 9/1000 ∧ smaller 1 3 = 16/125 := by
  have e (x : ℕ) : bank 1 3 x = (banked 1 3 x:ℝ)/10^3 := by
    simp only [bank,weight,banked]
    split <;> simp
  have u (x : ℕ) : min (weight 3 x) (weight 3 (x+1)) = (overlap 1 3 x:ℝ)/10^3 := by
    rw [weight,weight,overlap,Nat.cast_min,min_div_div_right (by norm_num : (0:ℝ)≤10^3)]
  rw [lower,smaller]
  simp only [e,u,tally_cast,three_rounds.1,three_rounds.2.1]
  norm_num

end

end CollatzAnalysis.Pairs
