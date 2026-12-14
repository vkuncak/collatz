import CollatzAnalysis.BeyondCenter
import Collatz.TimeAndHeight

/-!
# Why the upper restriction on the height matters

The three largest entries are first discovered two steps,
one step, and zero steps before the deadline. Their total
height and total time give a different limiting ratio.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

theorem top_set (m : ℕ) :
    highSet (2^(m+2)) (m+2) (3^(m+1)) =
      {4*3^m-1,2*3^(m+1)-1,3^(m+2)-1} := by
  ext y
  simp only [highSet,destinations,mem_filter,List.mem_toFinset,mem_insert,mem_singleton]
  norm_cast
  exact Collatz.ResidueProduct.top_three m y

theorem top_ages (m : ℕ) :
    remaining (2^(m+2)) (m+2) (3^(m+1)) = 3 ∧
    tally (highSet (2^(m+2)) (m+2) (3^(m+1))) = 19*3^m-3 := by
  have v : 0<(3:ℕ)^m := by positivity
  have a : 4*3^m-1 ∉ ({2*3^(m+1)-1,3^(m+2)-1}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton,Nat.pow_succ]
    omega
  have b : 2*3^(m+1)-1 ∉ ({3^(m+2)-1}:Finset ℕ) := by
    simp only [mem_singleton,Nat.pow_succ]
    omega
  obtain ⟨x,y,z⟩ := Collatz.FirstRows.top_layers m
  simp only [remaining,tally,top_set,sum_insert a,sum_insert b,sum_singleton,
    unused_eq x,unused_eq y,unused_eq z]
  constructor
  · rw [show m+2-m=2 by omega,show m+2-(m+1)=1 by omega,Nat.sub_self]
    norm_num
  rw [Nat.cast_sub (by have := Nat.one_le_pow m 3 (by decide);omega),
    Nat.cast_sub (by have := Nat.one_le_pow (m+1) 3 (by decide);omega),
    Nat.cast_sub (by have := Nat.one_le_pow (m+2) 3 (by decide);omega)]
  push_cast
  ring

theorem top_time_height :
    Tendsto (fun m : ℕ => tally (highSet (2^(m+2)) (m+2) (3^(m+1))) /
      (3^(m+1)*remaining (2^(m+2)) (m+2) (3^(m+1)))) atTop (𝓝 (19/9)) := by
  have q := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).const_div_atTop
    ((1:ℝ)/3)
  have h := q.const_sub (19/9)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with m
  rw [(top_ages m).1,(top_ages m).2,pow_succ]
  field_simp
  ring

theorem unequal_speed : speed < 19/9 := by
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  rw [speed_formula]
  linarith [log_pos (by norm_num : (1:ℝ)<2)]

end CollatzAnalysis.Table
