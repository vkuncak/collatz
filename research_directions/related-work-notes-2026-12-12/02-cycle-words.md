# 2b. How far must an integer cycle be from a Christoffel word?

This is a consequence for our search of the [1997 extremum](02-christoffel.md)
of Halbeisen and Hungerbühler. The [second maximum](02-second.md)
shows that purely combinatorial near-maximizers exist. Here we use
integrality to obtain quantitative separation in the **word**, even
when the gap between the two largest objective values is relatively
small. These are ordinary proofs for the project, without a claim of
priority.

## Two tests

Let $d$ be the parity word of a positive integer shortcut cycle of
**least** period $N\ge2$ with $r$ odd inputs. Let $w$ be any rotation
of the upper Christoffel word of the same length and weight, and put
$\kappa=\log_2 3$. Count $H$ positions where $d$ and $w$ disagree.
We use the external logarithm estimate of Rhin, with the same
[source qualification as the landing proof](../landing-dynamics-2026-12-12/CYCLES.md),
via [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf).
It is the only external estimate needed for the following inequalities.

**Scattered changes.** We must have

$$
\frac{N}{2H+2}-1
<14.3\log_2 N+\kappa(1+H/2). \tag{1}
$$

In particular, along any hypothetical sequence of such cycles with
$N\to\infty$, the lower limit of $H/\sqrt N$ is at least
$1/\sqrt\kappa$. For a bounded subsequence of $H/\sqrt N$ tending to
$c$, multiply (1) by $(2H+2)/N$ and pass to the limit to obtain
$1\le\kappa c^2$.

**Changes in one interval.** If all differences lie in a cyclic interval
of $t$ positions, then

$$
\frac{N-2t-2}{3}
<14.3\log_2 N+\kappa(1+t/2). \tag{2}
$$

For $N\ge8192$ this excludes every such replacement with $t\le N/5$.
Indeed $N/5-2/3>14.3\log_2 N+1.585(1+N/10)$ at 8192 and the
difference increases thereafter by differentiation. Likewise (1)
excludes $H\le2$ for $N\ge1024$ by setting $H=2$ and checking the
left endpoint and derivative.

## Proof

**Control the largest state.** For any cyclic block of length $l\le N$
the number of ones in $w$ differs from $lr/N$ by less than one,
by the ceiling formula. Exactly $H/2$ ones are gained and $H/2$ lost
in the full word. Thus every block of $d$ has at most $lr/N+B$ ones,
where $B=1+H/2$. Let $\Lambda=N\ln2-r\ln3>0$. For any rotation $u$
of $d$, expand the offset by suffixes. If $l_i=N-1-i$ and $b_i$
counts the ones strictly after $i$, then

$$
\frac{C(u)}{2^N}
=\frac12\sum_{i:u_i=1}\frac{3^{b_i}}{2^{l_i}}
\le \frac N2\,3^B,
$$

since $3^{r/N}<2$. Rhin gives $\Lambda\ge N^{-13.3}$, whence
$1-e^{-\Lambda}\ge N^{-13.3}/2$ by $e^x\ge1+x$. Every state is
therefore at most $3^B N^{14.3}$, using the rational cycle formula.

**A large repeated block forces a large state.** Two different cyclic
positions have distinct states by least period. If their next $L$
bits agree, the affine formulas for their $L$-step images have equal
offset and odd numerator multiplier $3^b$. Thus $2^L$ divides the
nonzero difference of the starting integers. The difference is
strictly smaller than the largest state. Consequently

$$
 L<14.3\log_2 N+\kappa B. \tag{3}
$$

**Find a long agreement.** There is a nonzero shift $s\bmod N$
for which $w$ and $\tau^s w$ agree outside a single pair of adjacent
positions. If $g=\gcd(N,r)>1$, use $s=N/g$, which gives exact equality.
Otherwise take $sr\equiv1\bmod N$. To see the effect, start from the
unrotated ceiling word. The shifted prefix counts are
$\lceil(kr+1)/N\rceil-1$. Compared with $\lceil kr/N\rceil$ they
are one smaller for $1\le k<N$ and agree at $k=0,N$. Only the first
and last bits change, adjacent on the circle. Rotating the reference
word rotates this pair.

It follows that $d$ and $\tau^s d$ disagree in at most $2H+2$
places. At least one disagreement exists, since agreement forever
would violate (3). Among the intervening gaps one contains at least
$N/(2H+2)-1$ agreeing bits. This proves (1). When all changes lie in
one interval, the disagreements are covered by that interval, its
translate and the exceptional adjacent pair. The complement has at
most three runs of total length at least $N-2t-2$. Apply (3) again
with $H\le t$ to get (2).

## Consequence for the compressed search

The [three nonbalanced test words](../../collatz_ordinal/counterexample_search/theory/RESULTS.md)
change the first ten letters of the balanced control with

$$
N=217\,976\,794\,617,\qquad r=137\,528\,045\,312.
$$

The lower and upper mechanical words are rotations here. Indeed for
coprime parameters the shift above changes the ceiling prefix counts
to floors at every length. Coprimality also forces the displayed
period to be least if an integer cycle exists, since repetition would
divide both counts. By (2) we can exclude arbitrary weight-preserving
changes anywhere in a single cyclic interval of up to
**43,595,358,923** bits. Even for scattered changes, substituting
$H=370\,000$, $\log_2 N<38$ and $\kappa<1.585$ into (1) gives a
contradiction. At least **370,002** bits must differ since $H$ is
even. The earlier three exact interval certificates remain independent
of the external logarithm bound.

These tests leave words with large, well-separated differences. They
give neither a complete cycle exclusion nor a restriction on a
nonperiodic trajectory without further work.
