# Which arrival clocks does the comparison cover?

Keep the [safe path](README.md) of length $t$ from $x>0$.
Write $h$ for its number of rises. Fix its endpoint throughout.

## At exactly r rises, for every r from 0 to h

Trace back to the input of the $r$th rise counting from the
end. For $r=0$ use the endpoint itself. This is the least
source of any path to the endpoint with exactly $r$ rises,
regardless of time. Its suffix has the least duration and this
source cannot realize that rise count at another duration.

**Proof.** Take the indicated suffix as reference, say of
length $v$ from $z$. It is safe and begins with a rise if
nonempty. A shorter path has strictly fewer rises by comparing
with the equally long final part of the suffix. Equal time
gives a source at least $z$ by [dominance](README.md). Suppose
an arrival from $y$ takes $m+v$ steps with $m>0$. Let $g$
count the rises in its first $m$ steps. Again by dominance,
$3^g z\le T^m(y)$. But $3T^m(y)\le 2\cdot3^g y$. The first
step alone gives this saving and no subsequent step spoils it.
Thus $3z\le2y$. This last argument still works if the longer
arrival has *at most* as many rises as the reference.

## Allowing any count up to h

Require a nonempty word with the first fall at position at least
2 and successive falls at least 3 positions apart. The first
two distinct sources over all times with at most $h$ rises are
$$
 x,\qquad T^j(x),\qquad
 j=\begin{cases}3&\text{if the word begins with }110,\\1&\text{otherwise.}\end{cases}
$$
Only the original duration works for the first source.

To prove this, split the word from the left into $110$ whenever
possible and single rises otherwise. Every block increases
the value, and the internal states in $110$ exceed its end.
Thus among later states of our path the first block endpoint
is least. It is itself an allowed source by dropping the first
block. A shorter rival cannot beat the start of the matching
suffix. At equal time the [next source](README.md) costs $3x+1$.
A longer rival starts at least at $\lceil3x/2\rceil=T(x)$.

**Literature.** This extends [Byoungwoo Lee, *Arithmetic Competition,
Protected Inverse Trees, and Chronological Flux for the Collatz Map*,
v1.0, Theorem 7.1](https://zenodo.org/records/24912676/files/CSFS_P1_v1.0.pdf)
from prefixes of $(110)^\infty$ to arbitrary words of the displayed
form. It adds the exact second source. Theorem 7.2 there concerns
competitors with a **surplus** of rises, a separate issue. This
comparison also differs from [the population results at fixed
odd depth](../inverse-competition-2026-12-13/LITERATURE.md).
We make no priority claim. [OddFront.lean](../../lean/Collatz/OddFront.lean)
proves both assertions in full. See [the checks](../../lean/odd_front_verification.txt).

## At a fixed time, losing r rises

More generally consider any two paths of equal length with the
first endpoint at most the second. Suppose that in every pair of
aligned suffixes the first path has at least as many rises. If the
total surplus is $r$ then
$$
                        3^r(x+1)\le y+2^r .
$$
Equality requires $r$ initial rises in the first word and $r$
initial falls in the second. When the endpoints agree and the
first path is safe, equality is achievable if and only if it
begins with those rises ($r\le t$). Follow $r$ halvings to
$T^r(x)$ and then copy the rest.

For the proof strip off the first steps and apply the estimate
to the tails. Two falls need $3^r\ge2^r$. Two rises yield the
claim by integrality, since the possible excess on the left
is at most $(3-2^r)/3<1$. A rise against a fall gives the
bound exactly from the tail with surplus $r-1$. A fall against
a rise gives a strict inequality using the tail with surplus
$r+1$. In the two equal-parity cases equality at $r>0$
is impossible by parity. This also proves the necessity of the
first $r$ letters.

## At equal balance with 2e more steps

For every safe path the price is
$$
                   4^e(x+1)\le3^e(y+2^e),\qquad e\ge0 .
$$
Here the rival reaches the same endpoint and the same number
of rises minus falls. The bound is attained for some $y$ if
and only if $3^e\mid x+1$. Necessity is immediate by coprimality.
For sufficiency prepend $e$ halvings and $e$ rises into $x$.

**Proof.** Let $z=T^{2e}(y)$. If the first $2e$ inputs have
$f$ falls, the remaining $t$ steps have $r=e-f$ fewer rises
than the reference and $r\ge0$ by dominance. Thus
$$
 3^r(x+1)\le z+2^r,\qquad
 4^e(z+1)\le3^{e+r}(y+2^f).
$$
The first extra allowance can be absorbed into the second since
$4^e(2^r-1)\le3^{e+r}2^f(2^r-1)$, using
$4^e\le6^f9^r$ and $f+r=e$. The conclusion follows.

[RiseDeficit.lean](../../lean/Collatz/RiseDeficit.lean)
verifies the inequalities and both equality tests. See
[the checks](../../lean/rise_deficit_verification.txt).
The [long-prefix comparison](../word-growth-2026-12-13/SECOND.md)
also treats words that can have consecutive falls. These hypotheses
are incomparable. Under spacing we can take **all** $e$ and
discard the requirement of a long initial climb.
