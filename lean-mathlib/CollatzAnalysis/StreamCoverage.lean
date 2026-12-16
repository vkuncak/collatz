import CollatzAnalysis.PowerSeparation
import Collatz.StreamFalsePath

/-!
# Bounded descent on an entire arithmetic progression

The core equivalence for the tail of a progression uses no analytic
estimate. Here we apply the verified gap to include every positive
index. The initial member can be smaller than the modulus.
-/

namespace CollatzAnalysis.StreamCoverage

open Collatz Collatz.Coverage

theorem all_positive {k b q x : ℕ} (odd : q%2=1) :
    (∀ u, 0<u → Drops k (member b q x u)) ↔ Contracts (min k b) x :=
  Coverage.all_positive power_gap odd

theorem whole {k b q x : ℕ} (odd : q%2=1) :
    (∀ u, Drops k (member b q x u)) ↔ Drops k x ∧ Contracts (min k b) x :=
  Coverage.whole power_gap odd

end CollatzAnalysis.StreamCoverage
