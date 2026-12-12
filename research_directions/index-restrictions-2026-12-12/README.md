# Further restrictions on the Collatz landing index

**Every nonconverging orbit of $F$ visits the following union infinitely often.**

$$
 k\bmod27\in\{6,9,15,18,24,26\}.
$$

Here $x=27k+20$, and $F(k)=\lfloor L(x)/27\rfloor$ uses the first
positive shortcut landing at 1 or back in $S=20+27\mathbb Z_{\ge0}$.
The [previous study](../landing-dynamics-2026-12-12/README.md) proves
that convergence of every index to zero is equivalent to Collatz.
The six classes leave $6/27$ of the indices, hence $6/729$ of the
original positive integers. They need not contain every visit or the
smallest point of a cycle. It suffices to prove convergence on these
six classes alone.

## Why powers of three keep appearing

Each odd shortcut step multiplies the input coefficient by 3.
A word with $o$ odds and $g$ total steps satisfies
$2^g y=3^o x+B$. Thus the word determines the arrival $y\bmod3^o$.
In the other direction, prescribing $g$ parity bits fixes the
departure $x\bmod2^g$. Each digit system carries different information.

On a nonconverging orbit, consider late visits that set records for
the accumulated score $317o-200g$ among the six classes. Their recent
history cannot contain too many halvings. Only an exponentially
small fraction of all ternary addresses can come from these histories.
The [proof](SPARSE.md) makes the selection and the stopping test precise.

| Index modulus | Nested test | Separate minimum for the graph test |
|---:|---:|---:|
| 27 | 6 | 6 |
| 81 | 15 | 12 |
| 243 | 30 | 29 |
| 729 | 69 | 66 |
| 1,594,323 | 31,516 | not determined |

The middle column refines the preceding levels. The last column
optimizes separately at each modulus. For example its set modulo 81
contains 17, whose reduction modulo 27 is absent from the first row.
Arbitrary intersections of sufficient sets need not be sufficient.

## Three consequences

* **A single sparse test.** Instead of fixing $d$, inspect
  $d=\max(3,\lfloor\log_3 k\rfloor)$ digits at each positive $k$.
  Every nonconverging orbit visits the resulting decidable set
  infinitely often. In every interval of $X$ consecutive indices
  it has $O(X^{0.95})$ members. [Proof and algorithm](SPARSE.md)
* **A limit on graph compression.** At index modulus $3^d$ the
  minimum size of a set meeting every mixed expanding closed walk
  is $\beta^{d+o(d)}$, where $\beta=2.83951373\ldots<3$.
  [Sharp exponent proof](EXPONENT.md) · [Finite certificates](GRAPH.md)
* **A separate restriction on a least counterexample.** A smaller
  one-jump predecessor exists on exactly 9,334,988 of the 43,046,721
  index classes modulo $3^{16}$. A least nonconverging index avoids
  them. For two jumps no fixed modulus decides the property, even
  eventually. [Proof and exact enumeration](MINIMUM.md)

These last restrictions are on different objects. Even if an orbit
must visit a class, its least nonconverging index may be forbidden
there. A cycle can have incoming branches from outside the cycle.
The proof about a least global counterexample does not automatically
apply to the minimum of that cycle.

## A second computable return map

[Six.lean](../../lean/Collatz/Six.lean) defines `sixStep`, the first
strictly positive iterate of $F$ that reaches the union or zero.
`packedStep` numbers the six classes consecutively, reserving label
zero for termination. In particular,

| Label | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Index $k$ | 6 | 9 | 15 | 18 | 24 | 26 | 33 | 36 | 42 |

The label orbit $1\to2\to5\to3\to7\to9\to0$ means
$6\to9\to24\to15\to33\to42\to0$ at the selected visits.
The first transition skips $F(6)=5$ because $5$ lies outside the
six classes and $F(5)=9$.

### Formal and ordinary proofs

| File | Scope |
|---|---|
| [Residues.lean](../../lean/Collatz/Residues.lean) | A decreasing rank and a bound of $516x$ shortcut steps from positive $x$ to 1 or the six classes. Recurrence and cycle sufficiency. |
| [IndexHits.lean](../../lean/Collatz/IndexHits.lean) | For any decidable predicate with the specified hitting proof, an executable first positive return with minimality, sampling, convergence and periodicity theorems. |
| [Six.lean](../../lean/Collatz/Six.lean) | `good_recurrent`, `good_cycle`, `good_sufficient`, `sixStep_spec`, `packed_orbit`, `packed_periodic` and `packed_conjecture_iff`. |
| [CheckSix.lean](../../lean/CheckSix.lean) | Evaluations and 22 dependency checks. [Lean record](../../lean/six_verification.txt) includes kernel replay of 17 modules. |

The other moduli, optimized class counts, density-zero theorem,
asymptotic exponent and least-counterexample tests are ordinary
proofs. Their finite checks use Python integers and fractions.
No upper bound on a cycle length or universal convergence follows.

## Run and verify

From this directory, using Python 3.12 with assertions enabled and
the standard library, run

```sh
python3 -B jump.py --packed 1
python3 -B jump.py 20149203 --steps 5
python3 -B sparse.py --depth 5 --show
python3 -B make_weights.py
python3 -B check_graph.py
python3 -B check_minimum.py
python3 -B sparse.py --check --depth 13
python3 -B jump.py --check
```

[Check results](CHECKS.txt) include 15,000 comparisons of first
returns with direct shortcut trajectories. For the Lean development
run the following from `lean/` with 4.37.0-rc1.

```sh
lake build Collatz Collatz.Six
lake env lean CheckSix.lean
lake env leanchecker -v Collatz
```

## What is left

The retained fraction tends to zero, but the candidate set can
still contain infinitely many integers. On a divergent orbit the
witness may move to a different index at every depth. For a cycle
one maximum among the six classes passes all nested tests.

A next pointwise question is whether every positive member of the
adaptive set reaches zero or merges with a **smaller member of that
same set**. This is a new induction domain. Preserve the original
comparison index when passing between branches. A smaller predecessor
outside the adaptive set is useful for the old induction on all
indices and does not by itself certify descent in the new one.
