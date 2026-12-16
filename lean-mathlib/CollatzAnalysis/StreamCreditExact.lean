import CollatzAnalysis.PowerSeparation
import Collatz.StreamCompile

/-!
# Removing the separation assumption in Chapter 88

The core development uses the distance between powers of
three and two only for completeness. A positive result can
always be checked by inspecting the instruction. Here the
power gap follows from the proved effective estimate and
the finite certificates in `PowerSeparation`.
-/

namespace CollatzAnalysis.Credit

open Collatz Collatz.Credit

variable {d c r x u : ℕ}

theorem exact_meeting (l : Matched c r) (d x : ℕ) (p : 0<u) :
    Meeting d c (x+stride d r*u) ↔ byTime d c x :=
  Collatz.Credit.exact_meeting power_gap l d x p

theorem high_iff (l : Matched c r) (a : stride d r≤x) :
    Meeting d c x ↔ byTime d c x :=
  Collatz.Credit.high_iff power_gap l a

theorem compile (l : Matched c r) (d x : ℕ) :
    (∃ s v, Ticket d c r x s v) ↔ ∃ u, 0<u ∧ Meeting d c (x+stride d r*u) :=
  Collatz.Credit.compile power_gap l d x

theorem uniform (l : Matched c r) (d x : ℕ) :
    (∃ s v, Ticket d c r x s v) ↔ ∀ u, 0<u → Meeting d c (x+stride d r*u) :=
  Collatz.Credit.uniform power_gap l d x

theorem decide_all (l : Matched c r) (p : 0<u) :
    emit d c r x≠none ↔ Meeting d c (x+stride d r*u) :=
  Collatz.Credit.decide_all power_gap l p

theorem flat (a : stride d 3≤x) :
    (Meeting d 3 x ↔ Meeting d 4 x) ∧ (Meeting d 4 x ↔ Meeting d 5 x) :=
  Collatz.Credit.flat power_gap a

theorem six_first (u : ℕ) :
    Meeting 4 6 (1275+1296*u) ∧ ¬Meeting 4 5 (1275+1296*u) ∧
    ¬Meeting 3 6 (1275+1296*u) :=
  Collatz.Credit.six_first power_gap u

end CollatzAnalysis.Credit
