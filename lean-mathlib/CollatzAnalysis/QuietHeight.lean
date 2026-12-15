import CollatzAnalysis.AllWidths
import CollatzAnalysis.WideSign
import Collatz.QuietTest

/-!
# From an unsigned cycle to the heights of exact trajectories

The core arguments indicate where `Overflow.SmallError`
is needed. Here we supply that bound from earlier results.
The all-width version uses the two exact computations of
Chapter 55. For bit 63 it suffices to use the high-path
version and its single computation through $2^{32}$.
The exact interval below $2^{63}$ occurs only in
`with_exact_interval`, as an explicit premise.
-/

namespace CollatzAnalysis.QuietHeight

open Collatz Quiet Overflow

variable {b x p : ℕ}

theorem gain (b : ℕ) : Wraps b ↔ Unbounded b :=
  equivalence (ScoreBound.valid b)

theorem returning (b : ℕ) : Wraps b ↔ GainReturn b :=
  return_iff (ScoreBound.valid b)

theorem early (b : ℕ) : ¬Wraps b ↔ PeakBy b (2^b) :=
  peak_iff (ScoreBound.valid b)

theorem exponential (pos : 0<p) (lap : orbit (machine b) p x=x)
    (hit : 0<count b p x) : Families b p (count b p x) :=
  from_lap (ScoreBound.valid b) pos lap hit

theorem nine : Unbounded 8 :=
  (gain 8).mp Quiet.nine

theorem split (b : ℕ) :
    Digit.Ends b ↔ ¬Unbounded b ∧ ¬SmallLoop b :=
  stop_iff (ScoreBound.valid b)

theorem deadline (hb : 0<b) : Digit.Ends b ↔ ∃ n, Test b n :=
  test_iff hb (ScoreBound.valid b)

theorem finite_test (hb : 0<b) :
    Digit.Ends b ↔ ShortTest b (7*(2^b+1)+1) :=
  decision hb (ScoreBound.valid b)

theorem gain64 : Wraps 63 ↔ Unbounded 63 :=
  equivalence (Wide.valid (by decide))

theorem exact64 : (∀ x < 2^64, Wrap.Stops 64 x) ↔ ∃ n, Test 63 n :=
  test_iff (b:=63) (by decide) (Wide.valid (by decide))

theorem with_exact_interval
    (verified : ∀ y>1, y<2^63 → Reaches T y 1) :
    (∀ x < 2^64, Wrap.Stops 64 x) ↔ ¬Unbounded 63 :=
  with_interval (Wide.valid (by decide)) verified

end CollatzAnalysis.QuietHeight
