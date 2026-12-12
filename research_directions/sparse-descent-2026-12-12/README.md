# From sparse visits to smaller sources

Built on the [general Lean theorem](../../lean/Collatz/Sparse.lean)
and the [literature comparison](../sparse-formalization-2026-12-12/LITERATURE.md).
Write $S=\{27k+20:k\ge0\}$ and let $F$ record successive landings
in these coordinates with zero absorbing. Write $\mathcal A$ for
the adaptive set of indices. Collatz remains open.

## Which directions paid off?

1. **Preserve the size target.** For induction on $\mathcal A$ a
   successful comparison needs a smaller adaptive source.
   [Explicit partners](adaptive/README.md) give at least
   $\Omega(X^{351/700})$ strict first-return descents below $X$.
   In the larger family almost every source has the specified
   smaller adaptive partner. Arbitrarily long increasing runs persist.
2. **Use both arms of a merger.** For the least counterexample in
   all of $S$, the [finite merger table](inverse/README.md)
   improves the factor $2^{17}$ to $48$ with additive constant $26$
   and restricts the initial halvings to at most four. The remaining
   four-halving case has arbitrarily long prescribed intervals on
   which even unlimited incoming searches have low coverage.
3. **Count distinct endpoints.** The [two-sided estimate](entropy/BRIDGE.md)
   combines a ternary history and a binary future. Its application in
   [the image theorem](IMAGES.md) saves a fixed power beyond the
   earlier one-word entropy exponent $\theta=H_2(\log_3 2)$.
   This also gives a uniform bound on any single orbit and on the
   survivors of a computable smaller-source merger test.
4. **Separate visits from mergers.** Two new subsets of $\mathcal A$
   are visited infinitely often by every nonconverging orbit. The
   [seed test](RECURRENT.md) gives a logarithmic wait and an
   initial-interval exponent $\theta-9\cdot10^{-11}$.
   The [record test](UNIFORM.md) gives $\theta-10^{-12}$ uniformly
   in translated intervals via a [reverse estimate](entropy/SLOW.md).
   These are ordinary proofs. The constants inherited from the
   Subspace Theorem are ineffective. The tiny exponent savings do
   not predict an improvement on small inputs.
5. **Verify what changes to the map accomplish.** [Lean proves](../../lean/MODIFICATION.md)
   the two existence results in response to Vasilyev's Question 7.12.
   One modified map converges globally. Periodic modifications give
   uniform descent and bounded orbits.

## Check the arguments

From this directory run the following. The finite C++ and Python
certificates are part of the first two arguments. The entropy
checker verifies exponent inequalities and small identities. Neither
it nor the jump examples verify the asymptotic arguments.

```sh
python3 -B inverse/check.py
g++ -std=c++17 -O2 -Wall -Wextra -pedantic adaptive/inverse_budget.cpp -o /tmp/sparse-inverse-budget
/tmp/sparse-inverse-budget
python3 -B adaptive/check.py
python3 -B entropy/check_bridge.py
python3 -B recurrent.py --check
```

The [Lean receipt](../../lean/modification_verification.txt) records
the separate kernel replay. See [the publication log](../../CONTINUATION.md)
for the branch and source snapshots.

## Next pointwise test

Keep the original target and allow unequal clocks. At the four-halving
obstruction write $u+1=2^r w$ with $w$ odd. Work just beyond the exact
odd run and use the actual endpoint $4L(16u)+1=3^{r+b}w$ with the
last parity $b$. Test a source below $16u$ on the inherited
progression for $w$. In parallel, for adaptive induction test the
partner $(k-6)/9$ on the exceptional dyadic classes of the high
valuation family. The image estimates limit how many distinct
endpoints can survive. They cannot rule out a singleton.
