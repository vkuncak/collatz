import CollatzAnalysis.WrapPacking

/-!
# Summing over a simple 64-bit lap

Each state appears just once (`Machine.Lap.simple`).
Rotating all the states of a lap leaves any sum unchanged
(`Machine.shift`). For an even input the reciprocal weight
of its successor doubles. At an odd input the new weight
is at least $3/5$ of the old one, even if the numerator
wraps. Hence total weight $S$ and weight $O$ at odd inputs
satisfy $S\ge2S-7O/5$, so $S\le7O/5$.
-/

namespace CollatzAnalysis.Machine

open Collatz Finset
noncomputable section

abbrev W := Wrap.step 64

structure Lap (t x : ℕ) : Prop where
  pos : 0 < t
  closed : orbit W t x = x
  bad : ¬ Wrap.Stops 64 x
  simple : Set.InjOn (fun i => orbit W i x) (range t : Finset ℕ)

variable {t x : ℕ}

theorem Lap.above (c : Lap t x) (i : ℕ) :
    ¬ Wrap.Stops 64 (orbit W i x) := by
  rintro ⟨j,e⟩
  exact c.bad ⟨i+j,by rw [orbit_add];exact e⟩

theorem Lap.band (c : Lap t x) (i : ℕ) :
    2^32 < orbit W i x ∧ orbit W i x < 2^63 := by
  refine ⟨Wrap.lower_limit c.bad i,?_⟩
  have e : orbit W (t+i) x = orbit W i x := by rw [orbit_add,c.closed]
  rw [← e, ← Nat.sub_add_cancel (show 1 ≤ t+i from c.pos.trans_le (Nat.le_add_right t i)),orbit_succ]
  exact Wrap.lower

def line (g : ℕ → ℝ) (t x : ℕ) := ∑ i ∈ range t, g (orbit W i x)

theorem shift (lap : orbit W t x = x) (k : ℕ) (g : ℕ → ℝ) :
    line (fun y => g (orbit W k y)) t x = line g t x := by
  have a := sum_range_add (fun i => g (orbit W i x)) k t
  have b := sum_range_add (fun i => g (orbit W i x)) t k
  rw [Nat.add_comm k t] at a
  simp only [orbit_add,lap] at a b
  unfold line
  simp only [orbit_comm W k]
  linarith only [a,b]

def oddWt (x : ℕ) := if x%2 = 1 then wt x else 0

theorem one_weight {y : ℕ} (lo : 2^32 < y) (safe : ¬ Wrap.Stops 64 y) :
    2*wt y - 7/5*oddWt y ≤ wt (W y) := by
  have hi : 2^32 < W y := Wrap.lower_limit safe 1
  have p : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have q : 0 < (W y:ℝ) := by exact_mod_cast (show 0 < W y by omega)
  have u : W y ≤ T y := Nat.mod_le _ _
  unfold oddWt wt
  split
  · have a : 3*(W y:ℝ) ≤ 5*y := by
      exact_mod_cast (show 3*W y ≤ 5*y by unfold T at u;split at u <;> omega)
    field_simp
    linarith only [a]
  · have a : 2*(W y:ℝ) ≤ y := by
      exact_mod_cast (show 2*W y ≤ y by unfold T at u;split at u <;> omega)
    field_simp
    linarith only [a]

theorem all_weight (c : Lap t x) : line wt t x ≤ 7/5 * line oddWt t x := by
  have s := shift c.closed 1 wt
  change line (fun y => wt (W y)) t x = _ at s
  have h := sum_le_sum (s:=range t) (fun i _ => one_weight (c.band i).1 (c.above i))
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at h
  unfold line at *
  linarith only [h,s]

end
end CollatzAnalysis.Machine