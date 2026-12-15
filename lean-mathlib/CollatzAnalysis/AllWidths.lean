import CollatzAnalysis.WholeCost
import Collatz.ResidueConsequences

/-!
# A factor per overflow at every width

The small checks make it possible to drop the width
assumption altogether, and therefore to recover every
binary column of an exact orbit.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Overflow WordShape

theorem uniform : ResidueBound.Limit := fun {_ _} => factor

theorem valid (b : ℕ) : SmallError b :=
  ResidueBound.every uniform b

theorem faithful (b : ℕ) : Digit.Faithful b :=
  Overflow.faithful (valid b)

theorem wraps {b t x : ℕ} (pos : 0 < t)
    (lap : orbit (machine b) t x = x) (hit : 0 < count b t x) :
    11^count b t x*2^t < 10^count b t x*3^Wrap.odds (b+1) t x :=
  lap_gain (valid b) pos lap ((hit_iff b t x).mp hit)

theorem segment {b n x : ℕ} (size : x < 2^b)
    (last : 2^b ≤ T (orbit (machine b) n x)) :
    Gain b (n+1) x :=
  to_overflow (valid b) size last

theorem deadline {b k x : ℕ} (lo : 2^b ≤ x)
    (size : x < 2^(b+1+k)) :
    ∃ i ≤ k+2^(b+1), Digit.bit b (walk i x) = 1 :=
  column (valid b) lo size

theorem reading (b : ℕ) (x n : ℕ) :
    (∃ t ≥ n, 2^b ≤ walk t x) ↔ ∃ i ≥ n, Digit.bit b (walk i x) = 1 :=
  Overflow.tail (valid b) x n

theorem allbits {x n : ℕ} (pos : 0 < x) (long : x ≤ n) :
    joined x n = 2^((height x n).log2+1)-1 :=
  ResidueBound.cover uniform pos long

theorem periodic {x t : ℕ} (pos : 0 < x) (period : 0 < t) (closed : walk t x=x) :
    joined x (t-1) = 2^((height x (t-1)).log2+1)-1 :=
  ResidueBound.lap uniform pos period closed

end CollatzAnalysis.ScoreBound
