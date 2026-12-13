# Two consecutive landings cannot both attain the bound

Use the first return $L$ to $S=20\bmod27$ or to 1 and the
[sharp bound](COST.md) for $x\in S$,
$$
 R(x)=(4L(x)+1)^{\log_3 2}-4,\qquad
 U(x)=\frac{16}{9}\left(\frac34\right)^{E(x)}(x-2).
$$
Here $E(x)$ counts falls among the inputs to that jump. Define
$\eta(x)=\max(0,R(x)/U(x))$ on $S$, zero elsewhere. A jump to
1 therefore earns zero.

## Theorem

* If $y\in S$ and $4y+1=3^{a+2}$ with $a\ge2$, then
  $R(y)<2U(y)/3$.
* In particular, at least one of two consecutive jumps has
  $\eta<2/3$. For $n\ge2$,
  $$
   \prod_{i=0}^{n-1}\eta(L^i(x))<(2/3)^{\lfloor n/2\rfloor}.
  $$

Both results now have [Lean proofs without an external assumption](../../lean-mathlib/CollatzAnalysis/NoRepeat.lean).
The earlier proof from the explicit hypothesis `RhinTwo` is
retained. Neither proof uses the Subspace Theorem.

## Proof

Suppose that $y$ starts an equality case with $d+1$ falls.
The [classification](COST.md#all-equality-cases) gives
$3^d(y-2)=3\cdot4^d(2^b-1)$ for $b=2\cdot3^d(3n+2)$.
Eliminating $y$ gives
$$
 3^{d+1}(3^a-1)=4^{d+1}(2^b-1).
$$
Write $m=d+1$, $P=b+2m$ and $K=a+m$. We would have
$$
 0<2^P-3^K=4^m-3^m.
$$
At $d=0$ the difference is 1. For $d\ge1$,
$2\cdot3^d\ge3(d+1)$, so $P\ge8m$.
Now $4^m\le2^{P-1}$ forces $3^K>2^{P-1}$, hence $2K\ge P$.
Thus
$$
 4^m< (3/2)^{4m}\le (3/2)^K .
$$
Both cases contradict the power gap below. The strict two-thirds
bound follows by the dichotomy. Every equality case ends at such
a $y$, so each pair has a factor below $2/3$. The product bound
follows by grouping disjoint pairs and using $\eta\le1$ elsewhere.

## The power gap and its provenance

For $K\ge2$, $2^P>3^K$ implies $2^P-3^K>(3/2)^K$.
This is the same estimate as in the
[earlier inverse comparison for Mersenne starts](../../collatz_ordinal/arithmetic_rounds/round2/approximation/RHIN_TRANSFER.md).
For $2\le K<128$ check the first power of two above $3^K$.
[PowerGap.lean](../../lean/Collatz/PowerGap.lean) verifies all 126 cases
by kernel reduction and proves $(2K)^{14}<2^K$ for $K\ge128$
by induction, using $129^{14}<2\cdot128^{14}$.

## Discharging the hypothesis with two of the cycle comparisons

For larger $K$, failure would give $K<P\le2K$. Write
$\Lambda=P\ln2-K\ln3$. Failure of the separation yields
$$
       0<\Lambda=\ln(2^P/3^K)\le(2^P-3^K)/3^K\le 2^{-K}.
$$
The following three estimates give a contradiction in every range.

| Exponent $K$ of 3 | Why the period bound applies | Strict lower bound for $\Lambda$ |
|---|---|---|
| $128\le K<341$ | $P\le2K<2^{77}$ | $9/(10000\cdot2^{71})>2^{-128}$ |
| $341\le K<10^{100}$ | $P\le2K<2\cdot10^{100}$ | $2^{-341}$ |
| $K\ge10^{100}$ | [Marshall’s theorem](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md) | $\exp(-K/2^{80})>2^{-K}$ |

The first two rows use [neighboring fractions](../../lean-mathlib/CollatzAnalysis/Farey.lean)
from [the landing-period proof](../landing-period-2026-12-13/PERIOD.md#5-eliminating-all-periods).
The final comparison uses $\ln 2>1/2$. This checks precisely the
gap we need. It does not establish a polynomial irrationality measure
or the full inequality attributed to Rhin.

[PowerSeparation.lean](../../lean-mathlib/CollatzAnalysis/PowerSeparation.lean)
supplies `power_gap`. The consequences in
[NoRepeat.lean](../../lean-mathlib/CollatzAnalysis/NoRepeat.lean)
need no verification interval, cycle or logarithm premise.
From `lean-mathlib/` run `lake build CollatzAnalysis.NoRepeat`
then `lake env lean CheckNoRepeat.lean`. See the
[17 axiom queries](../../lean-mathlib/no_repeat_verification.txt).

## The earlier proof using Rhin

For $K\ge128$ the earlier proof uses
$$
 1\le P^{14}|P\ln 2-K\ln 3|.
$$
Take $u_0=0,u_1=P,u_2=-K,H=P$ in
[Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf#page=27),
which attributes the estimate with exponent $13.3$ for $H\ge2$
to [Rhin (1987)](https://doi.org/10.1007/978-1-4757-4267-1_11).
We rechecked the statement in Siefken. The stronger exponent
$7.616$ there is asymptotic and is unnecessary. In our range
the form is positive, and $\ln w\le w-1$ gives
$$
 3^K\le P^{14}(2^P-3^K)<2^K(2^P-3^K).
$$
This proves the required gap.

[The Mathlib proof](../../lean-mathlib/CollatzAnalysis/Rhin.lean)
uses `RhinTwo` as an argument. See the [finite checks](../../lean/power_gap_verification.txt)
and [statement and axiom checks](../../lean-mathlib/verification.txt).
The theorem concerns the fraction of a local upper bound. The
product is not the endpoint ratio $L^n(x)/x$. The denominator
is linear in the current state while the numerator takes a root
of the next state. No global exponent or convergence conclusion
follows just by multiplying these bounds.
