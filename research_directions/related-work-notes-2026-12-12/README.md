# Related work on Collatz dynamics

Five reading notes, started 12 December 2026. The point of each is to
identify which claims have earlier proofs, check the derivation and
extract statements one can actually use for the [landing map](../landing-dynamics-2026-12-12/README.md).
The deductions here are ordinary mathematical arguments. They carry
no priority claim or assertion of a new Lean verification.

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

## Reproduce the checks

From this directory run

```sh
python3 -B check.py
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
The second command rechecks the residue inequalities used in the
cycle proof. These runs do not verify the external literature or
replace the proofs of the uniform statements.
