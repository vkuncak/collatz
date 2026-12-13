import Lean.Elab.Tactic.Decide
import Collatz.PrefixMerge

/-!
Optional timing experiment with the already built checker. Neither this file
nor the native-evaluation axiom feeds into the kernel proof of reaches22.
-/

open Lean Elab Tactic

elab "measure_native" : tactic => do
  let start ← IO.monoNanosNow
  evalTactic (← `(tactic| native_decide))
  let stop ← IO.monoNanosNow
  logInfo m!"native_decide elapsed ns = {stop - start}"

namespace Collatz.Prefix.Benchmark

theorem native22 : sieve 400 22 = true := by measure_native

#print axioms native22
#print axioms Collatz.Prefix.checked22

end Collatz.Prefix.Benchmark
