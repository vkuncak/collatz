# Coordinated climbs of the shortcut map

Supplement to the [report](README.md) · [Guide example](../guide/coordinated_climbs.md) · [Research record](../research_directions/coordinated-climbs-2026-12-13/README.md)

Write $\kappa=\log_2 3$. We ask whether a fixed $\epsilon>0$ and
arbitrarily large positive integers $x$ admit a time $t$ with
$T^t(x)>x^{1.585+\epsilon}$. The distinction between $\kappa$ and
$1.585$ matters here. The question remains open in this investigation.

## A lower bound at almost every starting size

**Theorem.** For all but $O(X^{49/50})$ integers $1\le k\le X$,
put $n=\lfloor(\log_2 k)/20\rfloor$. At least $2^{n-7}$ distinct
positive $k$-bit starts $x$ satisfy

$$
 T^{k+3n}(x)>x^\kappa(9/8)^n.
$$

Up to that date each has $n$ isolated falls and $n+1$ increasing runs.
The local maxima followed by the endpoint are strictly increasing.
The density concerns bit lengths. It gives no positive density of starts.

[Full proof](../research_directions/coordinated-climbs-2026-12-13/DENSITY.md). Prescribe $m=k-17n$
initial odd inputs, then $n$ blocks of length 20 with one even input
per block. Put the first fall at offset 2 and allow each later offset
to vary from 2 through 17. The shifted parity residue $R$ is a sum of
independent choices in the sense that the summands depend on disjoint
coordinates. No statistical assumption is made. Multiplication by
$3^{-m}$ must put $R$ inside $(2^{17n-1},2^{17n})$ modulo $2^{20n}$.
A bound on coincidences of products of an integer and a word residue
controls the variance of a smoothed count over dilations. Powers of
three cover a quarter of the dilations, giving an exceptional fraction
at most $2^{20-2n/5}$ per period. Summing by size gives the claim.

The [two-climb result](../research_directions/landing-weights-2026-12-13/PEAKS.md)
gives a larger power of the logarithm on special inputs. Here the gains
are control of many rises, multiplicity and coverage of starting sizes.
Neither gives a fixed power improvement.

## How soon must a prescribed pattern work?

**Window theorem.** Fix $n\ge1$ and any of the above $16^{n-1}$ words.
Every interval of $2^{13n+5}$ consecutive nonnegative $m$ contains
at least $2^{10n+1}$ successful exponents for that word. Some $m$ in
each interval serves at least $2^{n-8}$ words. Conversely, a set of
exponents serving every word has size at least $16^{\lfloor3n/20\rfloor}$.

[Full proof](../research_directions/coordinated-climbs-2026-12-13/WINDOW.md). Strides of $2^{10n-2}$
make the upper half of the binary residue move linearly. Averaging over
two such shifts gives a square that can be bounded by orthogonality.
For the converse, vary only the last $\lfloor3n/20\rfloor$ blocks.
At a fixed $m$ all resulting candidates agree in enough parity digits
to identify the start uniquely. Hence they require different exponents.

## Formal and experimental scope

[Coordinated.lean](../lean/Collatz/Coordinated.lean) proves an integer
growth test, the sufficient bounds $y^{32}>x^{51}$ for $m=0$ and
$y^{29}>x^{46}$ for $m\le100n$ under the size and odd-count hypotheses,
the conditional implication for unbounded starts, the stride identity
and the counting principle for common parity prefixes. It checks the
238-bit witness, its 14 fall positions and its 380-bit endpoint at step
280. The theorem `word_iff` proves for arbitrary parity words that
one divisibility test on the shifted input suffices and is necessary.
`correction_append` proves the composition law. `divisibility_replay`
uses this test to verify the same example without forward iteration.
[Axiom checks](../lean/coordinated_verification.txt) use only
standard axioms. Both averaging proofs above are written arguments.

[Search and literature](../research_directions/coordinated-climbs-2026-12-13/README.md) give the exact
counts, the relation to the classical parity correspondence and the
distinction from stochastic models of maximum excursion. In particular
526 of $16^{10}$ words work with $m=0$ when the initial offset is free.
The deterministic question is whether **some** word works by $100n$
for unbounded $n$. A uniform theorem for every word cannot do this.

## A sufficient test at fixed initial length

[Proof, arithmetic error analysis and code](../research_directions/coordinated-climbs-2026-12-13/PHASES.md).
Widen the blocks to 516 steps, with 512 allowed positions per fall.
Let $Q=2^{516n}$, $K=2^{3n+2}$. For $a=3^{-m}\bmod Q$, let $P(h,a)$
be the average of $\exp(2\pi i haR/Q)$ over the shifted residues $R$.
The product decomposition across blocks makes it possible to certify
that the points $aR$ meet every open arc of length $2Q/K$ by checking

$$
 81 K^3 \sum_{h=1}^{K-1}|P(h,a)|^4<1.
$$

The proof uses a sine polynomial supported in frequency below $K$.
Distinct unordered pair sums of the offsets within each block give
a fourth moment estimate conditional on the previously exposed bits.
Over a full period at most a fraction $2^{21-5n}$ fail the test.
A missed interval would require one common frequency with amplitude
above $1/16$ on more than $n/4-1$ of the blocks.

For $m=0$, integer estimates prove the test at $n=3,4,5,6$.
Direct gap calculations prove coverage at $n=1,2$.
The Lean theorem `wide` gives the power comparison with exponent
$149/94=1.585+1/9400$ for hits with $m\le100n$ in this variant.
The phase argument and numerical certificates are outside Lean.
The averaging result permits every short initial length to fail.
