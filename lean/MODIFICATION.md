# Changing only a sparse set of odd steps

These Lean proofs give affirmative constructions for
[Vasilyev's Question 7.12, p. 33](https://arxiv.org/pdf/2611.20344v2).
The [earlier mathematical proof](../research_directions/sparse-formalization-2026-12-12/VASILYEV.md)
uses exact multiplier comparisons for periodic changes. The periodic
Lean construction uses a rational score, so the selected residues
can differ. Both use the shortcut map as input, and the modified
step on a removed odd input $x$ is $(x+1)/2$. Neither construction
proves convergence of the original shortcut map.

## A single modification with global convergence

[Modification](Collatz/Modification.lean) changes the first step at
$x\ge2$ exactly when no original step through $\lfloor\log_2 x\rfloor$
gives a value strictly below $x$. A first descent is preserved along
every unchanged start. Every changed start immediately descends.
The only positive cycle is $1,2$, and reaching 1 takes at most
$(x-1)\lfloor\log_2 x\rfloor$ steps. The same method accepts any
positive, nondecreasing time budget above 1.

[BinaryWords](Collatz/BinaryWords.lean) proves the binomial identity
on parity residues. [BinaryCount](Collatz/BinaryCount.lean) uses it to
bound the number of changes on any interval of length $n$ by
$7n^{19/20}$. Thus the change set has uniform density zero.

## Periodic modifications

[Periodic](Collatz/Periodic.lean) changes exactly the residues modulo
$2^k$ at which all original prefixes through $k$ have
$317o_j-200j\ge0$, with $o_j$ the number of odd inputs.
For $k\ge1$ the fraction of changed residues is at most $2^{-k/20}$.
Every path of $k$ steps in the modified graph has a strictly contracting
prefix, even when it takes different lifts at successive steps.
[PeriodicUniform](Collatz/PeriodicUniform.lean) proves that every
closed walk has multiplier below one. The minimum possible change
density is bounded by the exhibited density and hence tends to zero,
including when restricted to removals only.

[PeriodicBounds](Collatz/PeriodicBounds.lean) proves eventual repetition
and an eventual bound of $6^k$. It does not identify all small cycles.
The sharper asymptotic order for optimal changes in the earlier
appendix remains outside Lean.

## Reproduce

```sh
cd lean
lake build Collatz Collatz.Sparse Collatz.BinaryCount Collatz.PeriodicBounds
lake env lean CheckModification.lean
lake env leanchecker -v Collatz
```

[Examples and dependency checks](CheckModification.lean) · [Clean run](modification_verification.txt).
Lean 4.37.0-rc1 replayed 38 modules. The 31 selected declarations
use at most the three standard axioms.
