import CollatzAnalysis.ScoreRecords
import Collatz.DropNative

/-!
# Escaping components

Only these corollaries need the native check for the exact
32-bit interval. It supplies the floor on the whole escaping
trajectory, including the initial state.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz BandRecord Multiplier FirstRows

theorem escape32 {z : ℕ} (esc : Escapes T z) (t : ℕ) :
    2^t*(walk t z:ℝ) < Real.exp 1 * (3^(oddCount t z)*(z:ℝ)) := by
  have h := Score.escape_band esc (fun _ => DropScan.reaches32)
  have p : 2^32 < z := h 0
  exact high32 (by omega) (fun i _ => (h i).le)
    (fun i j l _ e => (escapes_iff_no_repeat T z).mp esc ⟨i,j,l,e⟩)

theorem rivals32 {z v : ℕ} (esc : Escapes T z) (w : Better v z) :
    11*v < 30*z :=
  Score.bounded_rival limit32 esc (fun _ => DropScan.reaches32) w

theorem best32 {z : ℕ} (esc : Escapes T z) :
    ∃ x, Meet T z x ∧ Best x ∧ 11*x < 30*z :=
  Score.representative limit32 (fun _ => DropScan.reaches32) esc

end CollatzAnalysis.ScoreBound
