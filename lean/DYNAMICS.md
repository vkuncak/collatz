# The landing map in Lean

For $x=27k+20$, the quotient $k$ is the state. There are two useful
ways to encode a terminal landing.

```lean
import Collatz.Repetitions
open Collatz

#eval indexStep? 2   -- some 0, meaning that 74 lands at 20
#eval indexStep? 4   -- none, meaning that 128 lands at 1
#eval indexStep 2    -- 0
#eval indexStep 4    -- 0
#eval (List.range 4).map fun i => orbit indexStep i 7   -- [7, 8, 3, 0]

#check index_conjecture_iff
#check index_periodic_iff
#check index_branch
#check stress_run_iff
```

The total self-map `indexStep k = landing (point k) / 27` uses natural
division. The states 20 and 1 have the same successor, so the quotient
commutes with every jump. In particular the precise convergence theorem is

```lean
theorem index_conjecture_iff :
    (∀ k, Reaches indexStep k 0) ↔ CollatzConjecture
```

No assumption about the existence of cycles is needed for evaluation.
The base [Lean project](README.md) provides the terminating first hit,
`gap`, `landing` and the finite loop test. These additional modules
import it. Use `import Collatz.Repetitions` for all the results here or
`import Collatz.Index` for just the maps and basic equivalences.

## Checking the proofs

Run from `lean/` with Lean 4.37.0-rc1 and the bundled standard library.

```sh
lake build Collatz Collatz.Repetitions
lake env lean CheckDynamics.lean
lake env leanchecker -v Collatz
```

The [test file](CheckDynamics.lean) checks examples and prints the axiom
dependencies of 35 theorems. All use only `propext`, `Classical.choice`
and `Quot.sound`. The [run record](dynamics_verification.txt) includes
kernel replay of the 14 modules, including the six base modules. The
earlier verification receipt covers its own original snapshot.

## Theorem map

| Module | Main results |
|---|---|
| [Landing](Collatz/Landing.lean) | `landing_sample` and `landing_time_iff` identify all positive stop times exactly. `landing_conjecture_iff`, `landing_periodic_iff`, `landing_escapes_iff` and `landing_merger_iff` transfer the orbit questions. `landing_section` gives a right inverse on the section. `landing_stopping_times` realizes every positive stopping time in jumps. |
| [Compression](Collatz/Compression.lean) | `gap_ge_three`, `gap_three_iff`, `short_run_iff`, `gap_cost` and `jump_period_bound` give shortest branches and bounds on jump counts relative to shortcut periods. |
| [Branches](Collatz/Branches.lean) | `landing_exits` identifies exactly 20 and 128 in the section as exits to 1. `run26` and `landing_burst` compute long odd runs. |
| [Index](Collatz/Index.lean) | `index_exit`, `index_exact`, `index_orbit`, `index_conjecture_iff`, `index_periodic_iff` and `index_section` give the two index maps, their dynamics and a right inverse. |
| [Lift](Collatz/Lift.lean) | `landing_branch` and `landing_branch_down` give affine translations for any returning input, up and down within the progression. |
| [Peaks](Collatz/Peaks.lean) | `landing_peak` and `landing_peak_large` prove that $x=3\cdot2^{6n+4}-1$ returns in $6n+6$ steps with $4L(x)+1=3^{6n+6}$ and $L(x)>nx$. |
| [Dynamics](Collatz/Dynamics.lean) | `index_branch` gives the affine translation rule for all indices other than 0 and 4. `index_examples` includes $F(64m+33)=81m+42$. |
| [Repetitions](Collatz/Repetitions.lean) | `branch_run_iff`, `index_branch_run_iff` and `branch_run_formula` give the divisibility test and exact growth of the absolute affine defect. `stress_run_iff`, `stress_run_bound` and `stress_run_exists` classify repeated `111100`, including an explicit input for each exact run length. |

The [research notes](../research_directions/landing-dynamics-2026-12-12/README.md)
also contain ordinary proofs of the sharp upper bound, the infinite
predecessor construction, the return law, typical descent and the
90-jump cycle lower bound. These results are outside this kernel replay.
Neither layer proves the Collatz conjecture.
