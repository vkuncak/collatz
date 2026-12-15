import CollatzAnalysis.WrapRotation

/-!
# A bound independent of the length of a lap

A marked state contributes to the budget of 1.83. At any
other odd state the reciprocal weight 32 steps later
is at least $40/11$ times as large (`Wrap.light`). Rotating
through 32 steps gives $O\le 1.83+11S/40$. Combining with
$S\le7O/5$ gives $O<3$ (`Machine.reciprocal`). Only the
packing argument used that the lap has no repetitions.
-/

namespace CollatzAnalysis.Machine

open Collatz Finset
noncomputable section

theorem small_weight {x : ℕ} (lo : 2^32 < x) (hi : x < 2^63)
    (safe : ¬ Wrap.Stops 64 x) :
    oddWt x ≤ largeShare x + 11/40 * wt (orbit W 32 x) := by
  have p := wt_nonneg (orbit W 32 x)
  by_cases o : x%2=1
  · rw [oddWt,ite_eq_left o]
    by_cases g : 20 ≤ oddCount 32 x
    · rw [largeShare,ite_eq_left (show marked x from ⟨o,g⟩)]
      linarith only [p]
    rw [largeShare,ite_eq_right (show ¬ marked x from fun u => g u.2),zero_add]
    have a := Wrap.light hi safe (by omega)
    have b : 40*(orbit W 32 x:ℝ) ≤ 11*x := by exact_mod_cast a
    have e : 2^32 < orbit W 32 x := Wrap.lower_limit safe 32
    have r : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
    have q : 0 < (orbit W 32 x:ℝ) := by exact_mod_cast (show 0 < orbit W 32 x by omega)
    unfold wt
    field_simp
    linarith only [b]
  · rw [oddWt,ite_eq_right o,largeShare,ite_eq_right (show ¬ marked x from fun u => o u.1)]
    linarith only [p]

theorem light_weight {t x : ℕ} (c : Lap t x) :
    line oddWt t x ≤ 183/100 + 11/40*line wt t x := by
  have p := pack (fun i _ => c.band i) c.simple
  have s := shift c.closed 32 wt
  have h := sum_le_sum (s:=range t) (fun i _ =>
    small_weight (c.band i).1 (c.band i).2 (c.above i))
  rw [sum_add_distrib,← mul_sum] at h
  unfold line at *
  linarith only [s,p,h]

theorem reciprocal {t x : ℕ} (c : Lap t x) :
    ∑ i ∈ range t, oddWt (orbit W i x) < 3 := by
  change line oddWt t x < 3
  linarith only [all_weight c,light_weight c]

end
end CollatzAnalysis.Machine