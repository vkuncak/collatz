import CollatzAnalysis.ScoreRecords
import Collatz.OverflowBits

/-!
# Counting the overflows for widths at least 63

Bit $b$ corresponds to the unsigned word of width $b+1$.
The bound below applies for $b\ge62$. Besides the multiplier
estimates it uses only the compiled exact height through
$2^{32}$. This version remains independent of any computation
of residues near one.
-/

namespace CollatzAnalysis.Wide

open Collatz Overflow WordShape

theorem valid {b : ℕ} (large : 62 ≤ b) : SmallError b :=
  calibrated ScoreBound.limit32 large

theorem factor {b t x : ℕ} (large : 62 ≤ b) (pos : 0 < t)
    (lap : orbit (machine b) t x = x) (hit : 0 < count b t x) :
    11^count b t x*2^t < 10^count b t x*3^Wrap.odds (b+1) t x :=
  lap_gain (valid large) pos lap ((hit_iff b t x).mp hit)

theorem segment {b n x : ℕ} (large : 62 ≤ b) (size : x < 2^b)
    (last : 2^b ≤ T (orbit (machine b) n x)) :
    Gain b (n+1) x :=
  to_overflow (valid large) size last

theorem deadline {b k x : ℕ} (large : 62 ≤ b) (lo : 2^b ≤ x)
    (size : x < 2^(b+1+k)) :
    ∃ i ≤ k+2^(b+1), Digit.bit b (walk i x) = 1 :=
  column (valid large) lo size

theorem reading {b : ℕ} (large : 62 ≤ b) (x n : ℕ) :
    (∃ t ≥ n, 2^b ≤ walk t x) ↔ ∃ i ≥ n, Digit.bit b (walk i x) = 1 :=
  Overflow.tail (valid large) x n

theorem solid62 {x n : ℕ} (pos : 0 < x) (long : x ≤ n) :
    joined x n >>> 62 = (2^((height x n).log2+1)-1) >>> 62 :=
  solid (fun _ => valid) pos long

end CollatzAnalysis.Wide
