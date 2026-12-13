# Inverse paths when two rises separate the falls

Consider the shortcut $T(x)=x/2$ at even inputs and $(3x+1)/2$
at odd inputs. Call the former a fall and the latter a rise.
Number the inputs starting with zero.

**Theorem.** Suppose the first fall, if any, occurs at a position
at least 2 and successive falls are at least 3 positions apart.
For **each positive prefix length** $i$, the two smallest
positive integers $y$ with $T^i(y)=T^i(x)$ are exactly
$$
                         x,\qquad 3x+1 .
$$
There is no bound on the total number of falls and no condition
on the last two steps. This includes arbitrary mixtures of
longer and shorter climbs. The second source is elementary since
$3x+1$ takes just one step to $T(x)$.

[Other arrival clocks and two sharp prices](DEPTH.md) cover
arbitrary duration at prescribed odd depth, and the cost of
extra steps at prescribed balance. [A finite comparison](STATES.md)
classifies every rival losing just one or two rises. The [application to the section](SECTION.md)
leaves one possible extra first return.

## Why the first source wins

Use the slightly larger class of **safe** paths. They need the
same spacing between falls, but may start anywhere, provided
every fall has input different from 1 modulo 3. The extra residue
condition holds after every rise. Safety passes to all subpaths.

For every safe path of length $t$ from $x$, and *any* path of
length $t$ from $y$ reaching the same endpoint, the rise counts
satisfy
$$
 h_x=h_y+r,\qquad r\ge0,\qquad 3^r x\le y .
$$
Apply this simultaneously to every pair of suffixes the same
distance from the endpoint. In particular the safe path maximizes
the number of rises at all inverse depths. If the first two
steps are rises (or all steps when shorter), equal counts force
equal sources.

**Proof.** Write $B=C/3^h$ using the [shifted correction](../word-growth-2026-12-13/WORD_COST.md).
It starts at zero for the empty word. Prepending a rise multiplies
it by $2/3$. Prepending a fall gives $1+2B$. Therefore $B<9$ for
a safe path, $B<6$ after requiring one initial rise, and $B<4$
after requiring two. The inequalities follow by induction, since
$1+2\cdot4=9$. Truncation at the end causes no difficulty.

Now induct on the length, proving the count, size and uniqueness
statements together. The tail comparison leaves one possibility
for $h_y>h_x$. The first step from $x$ must be a fall, that from
$y$ a rise, with the tails tied. Our tail starts with two rises
or exhausts the word earlier. Tail uniqueness forces $T(x)=T(y)$.
But $T(y)\equiv2\bmod3$ would require $x\equiv1\bmod3$,
contrary to safety.

Given $r\ge0$, double the tail size inequality. Equal first
letters give $3^r x\le y$ immediately. For a rise against a
fall we get $3^{r-1}(3x+1)\le y$. For a fall against a rise
we get $3^{r+1}x\le3y+1$, which suffices by integrality.
Finally suppose the counts tie and our first two steps are rises.
The rival must also rise twice since it cannot make up any
deficit on the remaining suffix. Both starts are $3\bmod4$.
But the shifted endpoint formula gives $x\le y\le x+B< x+4$.
Thus $x=y$. With only one initial step use injectivity on odd
inputs. This completes the induction.

For a different rival $r\ge1$ forces $y\ge3x$. Equality would
give two initial odd inputs with $T(y)<3T(x)$, contradicting
the tail inequality. This proves the exact second source.

## Scope and sources

[Dominance.lean](../../lean/Collatz/Dominance.lean) formalizes
the complete argument. See `Spread.optimal`, `Spread.aligned_suffix`
and `Spread.Spaced.first_two`. From `lean/` run
`lake build Collatz.Dominance` then `lake env lean CheckDominance.lean`.
[The checks](../../lean/dominance_verification.txt) need only
the standard axioms.

[Lee, Theorem 7.1](https://zenodo.org/records/24912676/files/CSFS_P1_v1.0.pdf)
shows that on prefixes of $(110)^\infty$ no different positive
path with at most as many odd inputs can start as low, even at
a different duration. The comparison above includes *all* rivals
at the prescribed duration and nonperiodic words, and gives the
exact second source. These distinctions matter when comparing
with [odd-depth results](../optimal-prefixes-2026-12-13/RELATED.md)
and the [equal-balance theorem](../word-growth-2026-12-13/SECOND.md).
We make no publication priority claim.

This is a structural comparison on a family of words. Neither the
existence of an infinite positive path in this family nor a fixed
power gain in the [excursion question](../word-growth-2026-12-13/README.md)
follows from it.
