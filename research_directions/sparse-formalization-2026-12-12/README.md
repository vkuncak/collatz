# The sparse landing theorem in Lean

The complete statement is [`Collatz.Sparse.general_theorem`](../../lean/Collatz/Sparse.lean).
It formalizes the [nested theorem](../index-restrictions-2026-12-12/SPARSE.md)
at **every** depth, including the adaptive set and waiting time.
The [literature comparison](LITERATURE.md) discusses the scope of earlier
results and includes a separate argument about backwards orbits.

## What the theorem says

Write $x=27k+20$. One step of $F$ follows the shortcut orbit to its next
visit to this progression, returning the new index. Reaching 1 gives 0,
and $F(0)=0$. The shortcut map $T$ takes an even input to $x/2$ and an
odd input to $(3x+1)/2$.

* `A d` lists distinct residues modulo $3^d$. At depth 3 these are
  $6,9,15,18,24,26$. Each deeper list projects into every earlier list
  down to depth 3.
* Fix $d\ge3$. An $F$-orbit avoiding zero visits the list infinitely
  often. On a positive cycle **one point passes all depths**. Indeed, if
  each point failed at some depth, all would fail at the maximum of
  those finitely many depths. The argument needs no upper bound on
  the period.
* Put $D(k)=\max(3,\lfloor\log_3 k\rfloor)$ for $k>0$ and $D(0)=3$.
  The decidable set $\mathcal A$ tests each index at its own depth.
  Every $F$-orbit avoiding zero has infinitely many visits passing
  **both** this test and any one prescribed depth.
* The two counting bounds are

$$
 |A_d|^{20}\le729^{20}(3^d)^{19},\qquad
 |\mathcal A\cap[a,a+n)|^{20}\le4374^{20}n^{19}.
$$

The second bound is uniform in the starting index $a$. In particular
the largest fraction of candidates in any interval of length $n$ tends
to zero. This is a count of indices, with no assertion about the fraction
of time an orbit spends there.

**Convergence on $\mathcal A$ is equivalent to the Collatz conjecture.**
A descent or merger proof relative to this set still has to find a
smaller source **in the set** or establish convergence another way.

## Run it

From the repository root with the pinned Lean 4.37.0-rc1 toolchain
and the bundled standard library, run

```sh
cd lean
lake build Collatz Collatz.Sparse
lake env lean CheckSparse.lean
lake env leanchecker -v Collatz
cd ..
python3 -B research_directions/sparse-formalization-2026-12-12/check_tables.py --live
```

[The clean run](../../lean/sparse_verification.txt) includes the
[examples and 29 dependency checks](../../lean/CheckSparse.lean)
and kernel replay of all 32 modules. The combined proof depends only
on `propext`, `Classical.choice` and `Quot.sound`.
The optional [Python cross-check](check_tables.py) reconstructs the
two tables of 729 entries from their recipes and compares counts with
the Lean run through depth 9. With `--live` it also compares **every
accepted residue** in both implementations through depth 10. Lean verifies the needed integer
inequalities in the kernel without trusting Python.

```lean
import Collatz.Sparse
open Collatz Collatz.Sparse

#check general_theorem
#eval A 3                            -- [6, 9, 15, 18, 24, 26]
#eval (A 8).length                   -- 348
#eval decide (Ad 4 42)               -- true
#eval decide (Adaptive 168099)       -- true
#eval adaptive_hits.gap 20149203     -- 3 steps of F
#eval sparseStep 20149203            -- 168099
```

Use `Ad d k` to test one index without constructing the entire list.
`sparseStep` is the first strictly positive $F$-return to $\mathcal A$
or zero. It is total on all natural indices, including starts
outside the set. It preserves reaching zero. Its periodic points are
exactly the $F$-periodic points in $\mathcal A\cup\{0\}$.

## How the proof works

1. **Keep visits with a high score.** For a segment containing $o$
   odd inputs in $t$ shortcut steps, use the integer score $317o-200t$.
   [Small](../../lean/Collatz/Sparse/Small.lean) proves descent for
   $2\le x\le16384$. Above this range
   [Growth](../../lean/Collatz/Sparse/Growth.lean) proves a strict
   quantitative gain of score relative to actual growth. Along a
   trajectory avoiding 1 the score eventually exceeds any fixed
   threshold. At visits to the six starting classes take successive
   maxima, allowing ties.
2. **Trace a record backwards.** [Potential](../../lean/Collatz/Sparse/Potential.lean)
   bounds the negative score of every suffix ending at such a record
   by a function of its starting residue modulo 729, at most 502.
   [Search](../../lean/Collatz/Sparse/Search.lean) tests for an
   admissible inverse trace with $h=d-3$ odd inversions and at most
   $\lfloor(317h+502)/200\rfloor$ steps. The two possible predecessors
   of $v$ are $2v$ and, when integral, $(2v-1)/3$. One extra ternary
   digit suffices for each odd inversion. This gives periodicity of
   the test and nesting by truncation.
3. **Pay for the depth of the new index.** With $o$ odd inputs the
   endpoint is at most $2^o x$. Since $2<3$, sufficiently many odd
   inputs cover the endpoint's own depth as well as any fixed depth.
   [Depth](../../lean/Collatz/Sparse/Depth.lean) and
   [Recurrence](../../lean/Collatz/Sparse/Recurrence.lean) make this
   simultaneous choice explicit. [Cycle](../../lean/Collatz/Sparse/Cycle.lean)
   obtains the common witness on a finite cycle.
4. **Count the endpoints.** A parity word with $h$ odd inputs fixes
   the endpoint modulo $3^h$. [Words](../../lean/Collatz/Sparse/Words.lean)
   counts possible residues by padding words with initial even steps
   and bounding a weighted Pascal recurrence. Its key numerical
   inequality is $317^{317}<3^{190}200^{200}117^{117}$.
   [Counting](../../lean/Collatz/Sparse/Counting.lean) allows up to
   $3^6$ lifts of each endpoint residue modulo $3^{d+3}$.
   [Interval](../../lean/Collatz/Sparse/Interval.lean) uses nesting
   on the tail and a geometric sum at smaller scales.
   [Density](../../lean/Collatz/Sparse/Density.lean) applies these
   estimates to the actual lists and proves both zero-density limits.
5. **Bound the wait.** [Time](../../lean/Collatz/Sparse/Time.lean)
   uses a second residue table to reach 1 or the six classes within
   $192(\lfloor\log_2 x\rfloor+1)$ shortcut steps.
   [Waiting](../../lean/Collatz/Sparse/Waiting.lean) proves that for
   every $x>0$ and $d\ge3$ there is a strictly positive time

$$
 t\le 60\,000\,000d+43\,000\,000\,000(\lfloor\log_2 x\rfloor+2)+1
$$

at which $T^t(x)=1$ or $T^t(x)=27k+20$ with $k$ passing both tests.
These loose constants count shortcut steps. They exclude the cost of
evaluating membership and give no deadline for convergence.

## Further results outside Lean

The [ballot argument](BALLOT.md) sharpens the count for the same
practical test and improves the earlier asymptotic cover by a factor
of the depth. The [binary appendix](VASILYEV.md) addresses both
parts of Vasilyev's Question 7.12 on changes to the Collatz map.

The [sharper projected-graph exponent](../index-restrictions-2026-12-12/EXPONENT.md)
and the literature appendices have ordinary mathematical arguments.
The formal count here uses $19/20$ throughout.
