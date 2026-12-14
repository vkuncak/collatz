module

public import CollatzAnalysis.Reals
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# A factorial identity for the three-quarter mass

Use the convention of Mathlib's Stirling sequence. Squaring
the ratio removes every square root and leaves the square of
the central mass times $3n/2$.
-/

public section

namespace CollatzAnalysis.Table

open Real Stirling

theorem stirling_identity {n : ℕ} (h : 0<n) :
    stirlingSeq (4*n)^2/(stirlingSeq (3*n)^2*stirlingSeq n^2) =
      3/2*n*(((4*n).choose (3*n):ℝ)*3^(3*n)/4^(4*n))^2 := by
  have a := Nat.choose_mul_factorial_mul_factorial (by omega : 3*n≤4*n)
  rw [show 4*n-3*n=n by omega] at a
  rw [stirlingSeq,stirlingSeq,stirlingSeq,← a]
  push_cast
  simp only [div_pow,mul_pow]
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have u (x : ℝ) : x^(4*n)=x^(3*n)*x^n := by
    rw [← pow_add,show 3*n+n=4*n by omega]
  rw [u (exp 1),u (n:ℝ)]
  field_simp
  ring

end CollatzAnalysis.Table
