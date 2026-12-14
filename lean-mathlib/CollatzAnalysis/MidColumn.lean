import CollatzAnalysis.LayerLaw
import CollatzAnalysis.HalfHeight

/-!
# Two ways to split at the same height

For $256^n$ starts the height $432^n$ has a special role
at two different times. Take the states first discovered
at step $4n$, or take all the different states seen through
step $8n$. In each case the smaller states carry half the sum
in the limit. The first assertion is a midpoint theorem for
one new column. The second comes from the uniform law.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

def halfway (n : ℕ) := fresh (256^n) (4*n-1)

theorem halfway_room : Room (fun n => 256^n) (fun n => 4*n-1) where
  pos := Eventually.of_forall fun _ => by positivity
  time := tendsto_atTop_mono (f:=id) (fun n => by dsimp;omega) tendsto_id
  small := by
    have q := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ)≤16/256 by norm_num) (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards with n
    rw [div_pow, Nat.cast_pow,Nat.cast_ofNat,show (16:ℝ)^n=2^(4*n) by rw [pow_mul];norm_num]
    gcongr <;> first | omega | norm_num

theorem halfway_cut (n : ℕ) : (↑(256^n:ℕ):ℝ)*exp (speed*(4*n:ℕ)) = 432^n := by
  rw [central_exp,← eight_exp,eight_cut]

theorem halfway_sum (n : ℕ) :
    freshBelow (256^n) (4*n-1) (speed*(4*n:ℕ)) =
    ∑ y ∈ (halfway n).filter (fun y => y<432^n), (y:ℝ) := by
  rw [freshBelow,halfway,sum_filter]
  apply sum_congr rfl
  intro y _
  rw [halfway_cut]
  norm_cast

theorem halfway_center :
    Tendsto (fun n => (∑ y ∈ (halfway n).filter (fun y => y<432^n), (y:ℝ)) /
      (∑ y ∈ halfway n, (y:ℝ))) atTop (𝓝 (1/2)) := by
  have p : Tendsto (fun n : ℕ =>
      (speed*(4*n:ℕ) - speed*(4*n-1:ℕ))/width (4*n-1)) atTop (𝓝 0) := by
    apply ((width_top.comp halfway_room.time).const_div_atTop speed).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    simp only [Function.comp_apply,Nat.cast_sub (show 1≤4*n by omega),Nat.cast_one]
    ring
  apply (halfway_room.center (x:=fun n => speed*(4*n:ℕ)) p).congr
  intro n
  rw [halfway_sum]
  rfl

theorem two_halves :
    Tendsto (fun n => (∑ y ∈ (halfway n).filter (fun y => y<432^n), (y:ℝ)) /
      (∑ y ∈ halfway n, (y:ℝ))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (∑ y ∈ small n, (y:ℝ))/(∑ y ∈ sample n, (y:ℝ))) atTop (𝓝 (1/2)) :=
  ⟨halfway_center,small_half⟩

end CollatzAnalysis.Table
