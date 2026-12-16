import CollatzAnalysis.PowerSeparation
import Collatz.StreamWidth

/-!
# The low bits decide descent through their own horizon

The comparison in Chapter 70 needs the gap between distinct
powers of two and three. We supply the proof from this library
here so the conditional core statement has unconditional
counterparts without importing Mathlib into the core.
-/

namespace CollatzAnalysis.StreamDrop

open Collatz

theorem descent {k x : ℕ} (large : 2^k≤x) :
    walk k x<x ↔ 3^oddCount k x<2^k :=
  Bands.descent power_gap large

theorem same_descent {k x y : ℕ} (lx : 2^k≤x) (ly : 2^k≤y)
    (low : x%2^k=y%2^k) : walk k x<x ↔ walk k y<y :=
  Bands.same_descent power_gap lx ly low

theorem band_descent {k x B : ℕ} (large : 2^k≤x) (lo : 3^B<2^k)
    (hi : 2^k≤3^(B+1)) :
    walk k x<x ↔ walk k (2^k+x%2^k)<3^(B+1) :=
  Bands.band_descent power_gap large lo hi

theorem arithmetic_descent {w k x : ℕ} (limit : 3^(k-w)≤2^w) (large : 2^k≤x) :
    walk k x<x ↔ 3^Bands.count w k 1 0 (x%2^k)<2^k :=
  Bands.arithmetic_descent power_gap limit large

end CollatzAnalysis.StreamDrop
