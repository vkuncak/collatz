# Related work on Collatz dynamics

Ten reading notes, started 12 December 2026. The point of each is to
identify which claims have earlier proofs, check the derivation and
extract statements one can actually use for the [landing map](../landing-dynamics-2026-12-12/README.md).
The first nine notes give written arguments. Note 10 links to a
separate Lean development. We make no priority claim.

Unless a note explicitly uses the ordinary map $C$, a step means
$T(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$.
A landing is a first positive visit to $S=20+27\mathbb Z_{\ge0}$
or to 1. We write $F$ for the induced map in the index $i$ of
$x=27i+20$, with terminal index zero. An actual visit to 20 and
termination at 1 have different clocks.

| Paper | What to take away |
|---|---|
| [1. Soileau on linear operators](01-soileau.md) | Correct the constant term. The Cesàro target even at a single angle and one positive weight is equivalent to Collatz. A rate of order $1/N$ characterizes a weighted hitting-time sum. |
| [2. Fernández and Ibáñez on Christoffel words](02-christoffel.md) | Cite **Halbeisen and Hungerbühler (1997)** for the maximum, the extremizer and the sharper bound on rational cycle minima. See the [exact second maximum](02-second.md) and [quantitative separation of integer cycles](02-cycle-words.md). |
| [3. Hercher on local minima](03-hercher.md) | Read Theorem 23 with the 2026 correction. Counting local minima differs from counting landings. Lemma 9 applies exactly in the successful row following guide S27. |
| [4. Williams on coordinates](04-williams.md) | One possible visit per row, an explicit return on $5/16$ of the indices and a lower bound on a ternary bias in the output. The [appendix](04-crowns.md) checks the prime claims, crown counts and waiting times. |
| [5. Niu on paradoxical sequences](05-paradoxes.md) | The preprint was withdrawn. Use Terras and **Rozier and Terracol**. See the [classification through 32 returns](05-returns.md) and [local finiteness criterion](05-finiteness.md). |
| [6. Chang on one-bit mixing](06-chang.md) | The random-start law is classical. Any finite string of the two labels can occur on a complete orbit to 1, even at landings. A different one-bit test gives an exact pointwise equivalence. |
| [7. Asli on circle rotations](07-rotation.md) | Each lap of the trivial cycle adds a positive error. The sum stays bounded before repetition. A shrinking interval gives a computable sufficient set for the shortcut map. |
| [8. Liu on counting predecessors](08-liu.md) | The historical bound is stronger. Repair the free-tuple encoding by ranking choices, obtain two small weighted certificates and transfer the classical bound uniformly to moving targets with a height allowance. |
| [9. Ramzy on dyadic intervals](09-ramzy.md) | The density statement follows from earlier work. Cite Ramzy's 2026 proof for the coefficient test. Count four kinds of remaining starts even in the landing class and correct the incidental count. |

[10. Other Collatz formalizations](10-formalizations.md) follows the published results behind the code and gives the sources for the base $3/2$ lesson in Chapter 2.

[Chapter 3 of the guide](../../guide/collatz_research_guide.md) places
the notes with the relevant techniques. The earlier results and their
bibliographic records stay distinct from our deductions.

## What changes for the search?

The strongest immediate test is the [32-return result](05-returns.md).
For an actual return from $x$, let $P$ be total shortcut time and
$K$ the number of odd inputs so far. Through the first 32 returns,
the first $3^K<2^P$ at a return and the first landing strictly below
$x$ coincide if either occurs. This uses the external computation and
logarithm estimate specified in the proof. Even a single return can
take arbitrarily many shortcut steps. Conversely there is no guarantee
of a contraction within 32 returns. The two examples in that note
show why comparison at a later return has to retain the original
crossing time.

The [local finiteness criterion](05-finiteness.md) gives a separate
pointwise question on arbitrarily long segments, with no external
numerical bound. It permits different finite bounds at different
points. The [Williams calculation](04-williams.md) supplies a test on
the output of a single jump. Probabilities over starts do not give a
distribution theorem for successive positions on a specified orbit.

Two additional tests help distinguish what would count as progress.
The [one-bit construction](06-chang.md) rules out using fixed finite
balance at the proposed times as a necessary condition for convergence.
The [inverse bound](08-liu.md) works uniformly even as the target moves,
but permits starting far above it. The [dyadic count](09-ramzy.md) shows
that failing both a forward and a smaller-predecessor check still has
the same order as failing the coefficient test alone. The pointwise
smaller-source problem remains.

## Reproduce the checks

From this directory run

```sh
python3 -B check.py
python3 -B check_followups.py
python3 -B ../landing-dynamics-2026-12-12/check_cycles.py
```

The first command uses only the Python standard library. It checks
ordinary prefixes and the odd-run merger through 4096, all rotation
classes through length 16, the numerical word bounds, the first 65,536
landing indices for the row formula, the harmonic function on residues,
the covering congruences and the inverse-prefix lemma. It recovers
593 pairs on the small rectangle $3\le n\le4614$, $1\le j\le92$ and
checks all four rational comparisons in the 32-return proof. Use
`python3 -B check.py --primes` to include the SymPy replication of the
prime tables with the limitations specified in [the appendix](04-crowns.md).
The second command uses only the standard library. It realizes
complete orbits with specified samples, checks the sign in Chang's
finite count and the two phase identities, verifies the rank construction
through $t=8$ and both integer weight certificates, and reproduces
Ramzy's two formula columns through $n=25$ and six corrected counts.
The third command rechecks the residue inequalities used in the
cycle proof. These runs do not verify the external literature or
replace the proofs of the uniform statements.
