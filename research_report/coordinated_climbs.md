# Coordinated climbs of the shortcut map

Supplement to the [report](README.md) · [Guide example](../guide/coordinated_climbs.md) · [Research record](../research_directions/coordinated-climbs-2026-12-13/README.md)

Write $\kappa=\log_2 3$. We ask whether a fixed $\epsilon>0$ and
arbitrarily large positive integers $x$ admit a time $t$ with
$T^t(x)>x^{1.585+\epsilon}$. The distinction between $\kappa$ and
$1.585$ matters here. The question remains open in this investigation.

## The unrestricted maximum at a fixed time

Define $M(k,t)$ to be the largest value at step $t$ among $k$-bit
starts. [The exact threshold theorem](../research_directions/word-growth-2026-12-13/README.md)
gives, for $n+2\le k$,

$$
 2\cdot 8^n M(k,k+3n)\ge 3^k9^n
 \quad\Longleftrightarrow\quad
 \min_{2^{k-1}\le x<2^k} e(k+3n,x)\le n
$$

where $e$ is the even count. The reverse exclusion uses the sharp
estimate $2^t(T^t(x)+1)\le3^{t-e}(x+2^e)$, keeping the additive
ones. [Lean](../lean/Collatz/WordGrowth.lean) also proves that a
successful band with $k\le4500n$ supplies a start exceeding exponent
$47466/29947$. The question is whether such bands are unbounded.

Put $B_k=\sup_t M(k,t)$. The maximal excursion constant of
[Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944) is
$\limsup_k(\log_2 B_k)/k$ by the [band comparison](../research_directions/word-growth-2026-12-13/LITERATURE.md).
Their Theorem 4.3 gives 2 in the random model. For the shortcut on
integers this is their Conjecture 4.2. [FixedTime.lean](../lean/Collatz/FixedTime.lean)
formalizes the interchange of the two maxima via integer thresholds.

## A local comparison of competitors

For $0<b\le k-2$ the minimum attained fall count, let $z$ be the
largest start with that count. Then every winner has $b$ falls
and lies in $[z+2-2^b,z]$. This follows by comparing the shifted
lower bound at $z$ with the upper bound at each rival.
[The proof and algorithm](../research_directions/word-growth-2026-12-13/FIRST.md)
give $2M(k,k+1)+1=3^k$ and $4M(k,k+2)+1=3^{k+1}$ for odd $k$
(the first formula holds for every $k\ge1$). For $k\ge3$ and $t>k$,
a single fall suffices to identify the unique winner whenever the
list of such candidates is nonempty. The list needs $k+1$ binary
congruences. Lean proves the comparison and verifies this search.

## A near-sharp maximum for a range of times

Put $H=\lfloor\log_2 k\rfloor$ and let $s=s(H)\ge1$ satisfy
$2^s=o(H)$. On a set of bit lengths of natural density one,

$
 M(k,k+v)=(1+o(1))3^{k+v-1}/2^v\qquad(1\le v\le s)
$

uniformly in $v$. A single start witnesses the lower bounds
throughout that range. To see the finite mechanism put
$L=g+s$, $B=2^L$. A hit has $x+1>2^k-2^{k-g}$ and one fall.
At most $2(B-1)^j$ lengths in an interval of $2B^j$ consecutive
lengths starting at $C\ge3+g+Lj$ can miss. This and the
corresponding two-sided estimates are
[formalized](../lean/Collatz/FallLengths.lean).

The [written proof](../research_directions/word-growth-2026-12-13/NEAR.md)
obtains the stated range using overlapping groups of exponent bits.
For $g\ge2$, $s\ge1$ and $k$ uniform on $[2^H,2^{H+1})$, count hits
whose fall follows $k-r$ rises with $g+3\le r\le H+2-s$.
As $L\to\infty$ with $(H-L)2^{-L}\to\lambda$ finite, this restricted
count tends to a Poisson law of mean $\lambda$. Close positions
exclude one another by congruence and sufficiently separated positions
use fresh digits. The restriction is essential to the proof.
The growing extra time is still sublinear in $k$.

## Large winners with prescribed time and multiplicity

**Theorem.** Let $n=\lfloor(\log_2 k)/c\rfloor$ and
$t=k+sn$. In the table $D=gn+\lfloor n/16\rfloor$. With
$O(X^{1-\delta})$ exceptions among lengths $k<X$, we have
$2M(k,t)>3^k k^{1/d}$ and at least $2^{D-9}$ distinct
$k$-bit starts satisfying
$
 T^t(x)>x^\kappa\max\{(3^{s-b}/2^s)^n,(\log_2 x)^{1/d}\}.
$
Each has exactly $bn$ falls, each followed by at least $q$
rises, including at the end. For $q\ge2$ all peaks and the
endpoint are strict records.

| $c$ | $s$ | $b$ | $q$ | $g$ | $1/d$ | $\delta$ |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 3 | 1 | 4 | 2 | $1/120$ | $33/320$ |
| 21 | 4 | 1 | 4 | 1 | $1/28$ | $17/336$ |
| 20 | 5 | 1 | 2 | 0 | $1/15$ | $1/320$ |
| 54 | 18 | 4 | 0 | 0 | $1/13$ | $1/864$ |

[The proof](../research_directions/word-growth-2026-12-13/DENSITY.md)
joins the shared prefix count below with a binomial lower bound.
[Spacing](../lean/Collatz/Spacing.lean) proves the composable record
test. [Density](../lean-mathlib/CollatzAnalysis/Density.lean) handles
arbitrary cutoffs. [Excursions](../lean-mathlib/CollatzAnalysis/Excursions.lean)
proves the individual and maximum estimates. The argument is
unconditional. Its first row improves both the multiplicity and
the exception exponent of the earlier argument at the same time.
The earlier construction additionally locates falls in specified blocks.

## Earlier count with one fall per twenty-step block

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

## Existence with the count and the size simultaneously

**Theorem (Lean, `exists_gain`).** For each $n\ge1$ and $C\ge0$ there
are $C\le m<C+2^{20n-4}$ and $2^{m+17n-1}\le x<2^{m+17n}$ with $m$
initial odd inputs followed by $n$ twenty-step blocks, each with
its only fall at offset 2. For $k=m+17n$ Lean proves

$$
 2^k8^n T^{k+3n}(x)\ \ge\ 3^k9^n x.
$$

The conversion to $T^{k+3n}(x)>x^\kappa(9/8)^n$ uses
$(3/2)^k>x^{\kappa-1}$. Hence this gives an infinite family without
the averaged result, leaving the bit length free to vary.

[Proof in Lean](../lean/Collatz/Realize.lean) · [Axiom checks](../lean/realize_verification.txt).
Set $d=2^{17n-3}+5$ and $x=2^m4d-1$. After the initial climb require
odd, odd, even, odd, odd followed by an arbitrary list $w$ of length
$20n-5$. Write $h$ for its odd count and $C(w)$ for its shifted
correction. By `word_iff` the condition is exactly

$$
 2^{20n-2}\mid 3^h(81d\,3^m+9)+8C(w).
$$

This holds modulo 8 for any odd $m$, since $d\equiv5\bmod 8$.
For $j\ge0$, adding $2^{j+1}$ to $m$ changes the right side by
an odd multiple of $2^{j+3}$. This follows by successive squaring
from $3^2=1+8$ and the odd coefficient of $3^m$. Choose between
the two exponents at each successive bit. Starting with the odd
member of $[C,C+2)$ leaves the final choice inside the stated
interval. The chosen blocks give $h=19n-4$.

This combines the classical parity correspondence and the same
power lifting as in the [two-climb construction](../research_directions/landing-weights-2026-12-13/PEAKS.md).
The window here is longer asymptotically than the written Fourier
bound above. It works with the extra constraint that the shifted
factor $(x+1)/2^m$ is fixed in advance. The estimate does not show
that any hit occurs by $100n$ for arbitrarily large $n$.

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
standard axioms. The two earlier Fourier arguments are written proofs.
The new count of large winners above is checked through the power bounds.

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

## A uniform bound for finitely many visits

For fixed $J$, all endpoints $y=T^t(x)$ with at most $J$ visits
to $20\bmod 27$ in steps $1,\ldots,t$ satisfy
$y\le x^{\kappa+o(1)}$, where $\kappa=\log_2 3$. Even if long
ordinary pieces contain unboundedly many switches, only $4J+4$
affine offsets are needed. The rational Subspace Theorem, applied
once to the whole list with induction on exceptional relations,
bounds the total length of the $26\to26$ stretches. If $y\ge x^\delta$
for fixed $\delta>0$, then with $P$ steps outside those stretches,
$$
 \log_2(y+1)\le\kappa\log_2(x+1)-\kappa(\kappa-1)v_3(x+1)
 -(1-\kappa/2)P+o(\log x).
$$
The [derivation and sharp families](../research_directions/word-growth-2026-12-13/BOUNDED.md)
give equality of upper exponents for every fixed positive number
of landings in either coordinate. Compare the
[parity-complexity arguments](sections/paper173_descent.tex) and
[the earlier dictionary bound](../research_directions/shifted-runs-2026-12-12/DICTIONARY.md).
The dimension depends on the visit count. No estimate uniform in
that count is claimed. The [Mathlib proof](../lean-mathlib/README.md)
checks the elimination and finite divisibility bound with the special
case of the external theorem as a parameter.

The finite [visit inequalities](../research_directions/word-growth-2026-12-13/BOUNDED.md#a-sharper-test-before-using-number-theory)
are independent of the Subspace Theorem and hold for any arrival
count. In particular $2h+f(y)\le t+A+2J+f(x)$ for the tabulated grade
$f$ and self-step count $A$. The [conditional finite estimate](../lean-mathlib/CollatzAnalysis/Columns.lean)
now takes the actual Lean pieces as input and derives both the
integer precision bound for $A$ and the product bound for the endpoint.

[Visits.lean](../lean-mathlib/CollatzAnalysis/Visits.lean) proves
`visits_refined`, `bounded_visits`, `fixed_landings` and `many_visits`
using the single hypothesis `SubspaceAtTwo`. The refined estimates
in fact need only $y\to\infty$. The [finite error terms](../research_directions/word-growth-2026-12-13/BOUNDED.md#formal-real-estimates)
give a uniform linear bound on time above the endpoint cutoff.
The external theorem remains explicit in the [checked types](../lean-mathlib/verification.txt).

[Prescribing the second landing](../research_directions/word-growth-2026-12-13/SHORTEST.md)
strengthens the two-climb lower estimate from a selected shortcut
time to **each fixed landing depth at least two**, including the
induced map. The extra factor is $(\log x)^{\kappa-1}$ up to
constants. [PeakReturns.lean](../lean/Collatz/PeakReturns.lean)
checks the exact return and size tests in each interval of
$2^{r+D+2}$ peak parameters for second run length $r\ge3$ and any
$D$ prescribed bits. This accounts for both size and later
compatibility in a single construction.

## A second sharp envelope

For starts in $S$ outside $3\cdot2^{6n+4}-1$,
$4L(x)+1\le(x+2)^\kappa$. Equality holds precisely for
$x=2^{18n+14}-2$. [The proof](../research_directions/word-growth-2026-12-13/HEIGHTS.md) charges
the first fall separately, giving $16(z+1)\le27(x+2)$ at first
entry to residue 26. The odd cofactor of $z+1$ is at least 27,
which cancels the remaining constant exactly.
[Heights.lean](../lean-mathlib/CollatzAnalysis/Heights.lean)
now checks the previous sharp envelope and this improvement with
both equality classifications.

[The uniform fall bound](../research_directions/word-growth-2026-12-13/COST.md) uses
$\alpha=\log_3 2$ and $U=(16/9)(3/4)^E(x-2)$, with $E$ counting
all even inputs of the jump. Either $(4L(x)+1)^\alpha-4=U$ or
the same quantity is strictly below $2U/3$. Subtracting the
fixed point 54 of the affine upper estimate for $W(x)(x+1)$
gives exact multiplicative costs until the first visit to 26.
[Lean](../lean-mathlib/CollatzAnalysis/Cost.lean) proves the
dichotomy unconditionally as `landing_fall_bound`.

[All equality cases](../research_directions/word-growth-2026-12-13/COST.md#all-equality-cases)
are parametrized by the fall count $d+1$ and $n\ge0$. They have
$a=2\cdot3^d(3n+2)$, $x=2+9\cdot4^d(2^a-1)/3^{d+1}$, return word
$(01)^d1^a01$ and $4L+1=3^{a+2}$. Conversely, clearing the
equality with its terminal power determines the length progression
by lifting modulo powers of three. Among the remaining inputs
$x=2^{18n+11}-3$ satisfies $(4L+1)^\alpha-4=2U/3-3/2$.
Hence both constants are sharp. The [return calculations](../lean/Collatz/Extremal.lean)
and [real equivalence and sharpness](../lean-mathlib/CollatzAnalysis/Family.lean)
are fully formalized.

## Compatibility across jumps

For $y\in S$ with $4y+1=3^{a+2}$ and $a\ge2$, equality at $y$
would imply $2^P-3^K=4^m-3^m$, where $m$ counts its falls,
$K=a+m$ and $P\ge4\cdot3^{m-1}+2m$. This contradicts the
[power separation argument](sections/arithmetic_approximation.tex).
Thus at least one in each consecutive pair satisfies $R<2U/3$,
where $R=(4L+1)^\alpha-4$. The product of the positive parts
of $R/U$ over $n\ge2$ jumps is strictly below $(2/3)^{\lfloor n/2\rfloor}$.
See the [proof and limitations](../research_directions/word-growth-2026-12-13/PAIR.md).
[PowerGap.lean](../lean/Collatz/PowerGap.lean) checks the small powers
and the reduction. [Rhin.lean](../lean-mathlib/CollatzAnalysis/Rhin.lean)
checks the implications from the weakened universal estimate of Rhin,
stated explicitly as `RhinTwo`, to `separation` and `fraction_bound`.

The [unconditional route](../lean-mathlib/CollatzAnalysis/PowerSeparation.lean)
uses a weaker target. Failure implies $K<P\le2K$ and
$0<P\ln2-K\ln3\le2^{-K}$. For $128\le K<341$ use the second
[Farey comparison](../lean-mathlib/CollatzAnalysis/Farey.lean)
in the [period argument](cycle_bound.md). From 341 to $10^{100}-1$
use the first. Above this, Marshall’s estimate suffices.
Consequently [`NoRepeat.fraction_bound`](../lean-mathlib/CollatzAnalysis/NoRepeat.lean)
requires no logarithm hypothesis, cycle or interval verification.
The [17 checks](../lean-mathlib/no_repeat_verification.txt) include
the rational enclosure, the seven comparisons and the product theorem.

## Positive expansions and bounded visits

Fix $J,m$. For $x=\sum_{i=1}^m 2^{a_i}3^{b_i}c_i$ with all terms
positive integers and exponents nonnegative, the uniform bound at
all times with at most $J$ arrivals is
$$
 T^t x\le x^{1+o(1)}\left(\prod_i c_i\right)^{\kappa-1}.
$$
Thus $2^k+1$ has upper exponent one. So do all starts with a bounded
number of nonzero binary or ternary digits. A positive-length block
of zeros occupying a fixed fraction of the word also prevents exponent
$\kappa-o(1)$ at bounded visits. In the landing coordinate $4y+1=3^h u$,
the future bound becomes $y^{1+o(1)}u^{\kappa-1}$. See the
[proof, quantifiers and finite estimates](../research_directions/word-growth-2026-12-13/SPARSE.md).

The previous dominance requirement can be dropped for positive sums.
Orient an exceptional relation $E$ with $e_0\le0$. Given the form $L$
with $l_0>0$ and other coefficients nonnegative, choose $j$ minimizing
$l_j/e_j$ among $e_j>0$. Then $e_jL-l_jE$ preserves these sign
conditions and removes coordinate $j$. This allows a distinguished
term as small as 1. [Positive.lean](../lean-mathlib/CollatzAnalysis/Positive.lean)
checks the arithmetic implication of the stated height version of the
Subspace Theorem. [Sparse.lean](../lean-mathlib/CollatzAnalysis/Sparse.lean)
composes positive expansions with the corrections from the actual
walk and proves the growth bounds, including the subsequent gain
from a perfect landing.

## Correction complexity with no bound on visits

Let $\mu_d(N)$ minimize the sum of $\lceil\log_2 c_i\rceil$ over
positive expansions of $N$ with at most $d+1$ terms. For fixed
$d,e,r$ with $r>0$, every sufficiently long word realized at
$x<2^k$ satisfies
$$
 rt\le r(\mu_d(x)+\mu_e(C(w)))+k+2t .
$$
Indeed apply the positive sum inequality to $3^h(x+1)+C(w)$,
distinguishing $3^h$. This bounds the binary divisibility with
**no restriction on arrivals**. At $t=k+3n$ and $k\le4500n$,
$\mu_e(C(w))\ge(3-o(1))n$. If there are at most $n$ falls, any
fixed number of disjoint intervals covering them must contain
more than $1.26n$ rises for large $n$. See the
[proof and double-base comparison](../research_directions/word-growth-2026-12-13/WORD_COST.md).
[DigitCost](../lean/Collatz/DigitCost.lean) and [WordCost](../lean/Collatz/WordCost.lean)
prove the minimum and its behavior on words. [Words](../lean-mathlib/CollatzAnalysis/Words.lean)
checks the arithmetic theorem and the cover consequence with
`SubspaceHeight` explicit.

## Transferring counts to the actual lengths

Take $N$ distinct $L$-bit suffixes with $e$ falls after $1^m01^{P-1}$,
where $P\ge2$ and $L\ge1$. Put $B=2^P$, $D=2^L$, $Q=BD$. The shifted
roots of $01^{P-1}w$ agree at $-1\bmod B$. Sample $(aR+b)\bmod Q$
for uniform odd $a$ and uniform $b$. For the bin $[3D,4D)$ the
single probability is $1/B$ and the pair probability at most $1/B^2$.
Writing $b=Dj+c$, replace $a$ by $a+Dj$. The common residue removes
$Dj$ for all roots and the remaining shift is smaller than $D$.

Consequently in each period $Q/4$ of $3^{-m}\bmod Q$ a fraction
at most $8B/N$ of the lengths can have fewer than $N/(2B)$ distinct
$(m+L+2)$-bit starts for this family. This allows arbitrary suffix
families. See the [finite proof and hashing references](../research_directions/word-growth-2026-12-13/HASH.md),
[SharedPrefix](../lean/Collatz/SharedPrefix.lean) and
[`many_starts`](../lean-mathlib/CollatzAnalysis/Trials.lean).
Both parts are formalized unconditionally.

## Density one on the landing clock

The shared prefix argument extends to any odd modulus $G$ with
$8G\le B$. Replace the multiplier by $G^{-1}(3^{-m}+(3G+j)D)$
modulo $BD$. The common residue of the roots turns a hit $v$
into $Gv+(3G+j)D$ for the original multiplier. Vary $j$ over
$[0,G)$ to cover every initial class, paying a factor $G$ in
the exceptional fraction. [Formal proof](../lean-mathlib/CollatzAnalysis/Residues.lean).

For $G=27$ choose class 20 and end in $01$. With
$n=\lfloor\log_2(K+5)/20\rfloor$, outside $O(X^{319/320})$
index bit lengths $K<X$ at least $2^{\lfloor n/16\rfloor-19}$
different indices $i$ satisfy
$$
  F^n(i)>2i^\kappa\max\{(81/32)^n,(\log_2 i)^{1/15}\}.
$$
The $n$ landings from $27i+20$ take exactly $K+5+5n$ shortcut
steps. Every landing uses one fall and gives the least previous
index. The endpoints are distinct. [The derivation](../research_directions/word-growth-2026-12-13/INDEX.md)
includes a second family at $K+5+3n$ with more witnesses.
[CleanWords](../lean/Collatz/CleanWords.lean) proves the first-hit
and inverse statements. [IndexGains](../lean-mathlib/CollatzAnalysis/IndexGains.lean)
proves both growth statements and the density bounds.

## Simultaneous minima and exact prices of extra time

In all four density-one constructions, for every prefix the
initial source is uniquely least and the path uniquely fastest
among arrivals of equal balance. With $t=A+\ell$, assume $A>0$
initial rises and a tail with $d$ falls that is minimal among
length-$\ell$ words of identical shifted correction. For $x>26$
and $A\ge3d$ these two minima hold with unrestricted rival time.
For $A\ge3d+b$ and $3^b\mid x+1$ the least source with $2e$
extra steps is $4^e(x+1)/3^e-2^e$, $0\le e\le b$.

In the two families for $F$, the only other sources within
shifted ratio $4/3$ **or** two extra steps are $(4x-2)/3$
and $(4x+1)/3$. Both take two extra steps, and the second
appears only from step $A+2$ onwards. Neither belongs to
$20\bmod27$. This compares all equal-balance histories, without
a first-hit condition. It does not order histories of equal
landing depth with different balances.

[Proof and literature](../research_directions/word-growth-2026-12-13/SECOND.md) ·
[Time comparison](../lean/Collatz/FixedBalance.lean) ·
[All durations](../lean/Collatz/BalanceGap.lean) ·
[Three sources](../lean/Collatz/TwoRivals.lean).
Both density transfers are unconditional in the Mathlib project
([arbitrary starts](../lean-mathlib/CollatzAnalysis/Excursions.lean),
[section starts](../lean-mathlib/CollatzAnalysis/Returning.lean)).

## Fixed time with no balance restriction

Assume two initial rises and at least two rises between falls.
Take any two paths to the same state at the same time, one
satisfying this rule and one unrestricted. At every aligned
suffix the first path has $r\ge0$ more rises and the second
suffix source is at least $3^r$ times the first. At the full
length a tie in counts forces equal starts. The two smallest
sources at each positive prefix length are $x$ and $3x+1$.
[Proof and comparison with Lee](../research_directions/spaced-inverses-2026-12-13/README.md) ·
[Lean](../lean/Collatz/Dominance.lean).

## Arbitrary duration and sharp bounds from suffix order

For every $0\le r\le h$ the suffix starting at the input of the
$r$th rise counted from the end gives the least source and least
duration at exactly $r$ rises. For zero use the endpoint.
Allowing at most $h$ rises, the first two sources are $x$ and the end
of the initial $110$ block, or $T(x)$ if the word begins otherwise.
This extends Lee's Theorem 7.1 beyond periodic reference words.

For every aligned suffix order with $r$ surplus rises and the
first endpoint no higher than the second,
$3^r(x+1)\le y+2^r$. For the spaced family at equal balance and
$2e$ additional steps, $4^e(x+1)\le3^e(y+2^e)$ for all $e$,
with equality attainable exactly when $3^e\mid x+1$.
[Proof and literature](../research_directions/spaced-inverses-2026-12-13/DEPTH.md) ·
[Odd depth](../lean/Collatz/OddFront.lean) ·
[Prices](../lean/Collatz/RiseDeficit.lean).

## Exact classification at the first two deficits

For spaced words at fixed time and endpoint, put
$y+2^r=3^r(x+1)+a$, with $r$ the rival's shortfall in rises.
Both coordinates are nonnegative and $a+1<4\cdot3^r+2^r$.
Reading $1$ or $110$ updates this pair independently of the
reference source. Kernel reduction and induction on the unread
length exclude a closed set of 57 states. At $r=1$ the offsets
from $3x$ are 1 and 2. At $r=2$ the possible offsets from $9x$
are 5, 6, 7, 9 and 10. Each has an exact word condition.
[Table and comparison with Leen and Lee](../research_directions/spaced-inverses-2026-12-13/STATES.md) ·
[State transition](../lean/Collatz/RivalStates.lean) ·
[Classification](../lean/Collatz/TwoDeficits.lean).

## Equal balance inside the section

At the same balance and endpoint a safe path from $x>26$
requires $(64/51)^e x\le y+1$ from any rival $y$ using $2e$
extra steps. For spaced words from $x\in S$, the full list
up to four extra steps **or** $y\le16x/9$ contains only one
possible other member of $S$. It is $(16x-5)/9$, present
exactly if $x\equiv209\bmod243$. It adds the first return
$F(16m+13)=9m+7$ and so disappears when the number of
visits is fixed as well. [Proof and comparison](../research_directions/spaced-inverses-2026-12-13/SECTION.md) ·
[Lean](../lean/Collatz/FiveSources.lean).

## Sharp gap at equal balance and equal visit count

Let $x,y\in S$, let the $t$-step path from $x$ be spaced as above,
and let the $u$-step path from $y$ have the same endpoint, balance
and number of visits to $S$ at positive times. Either $(y,u)=(x,t)$,
or $u\ge t+10$ and $243y\ge1024x+877$. Equality in either bound holds
precisely for
$$
 x=1343+6561k,\quad y=5663+27648k,\quad u=t+10
$$
when the reference starts with $110$ and the remaining suffix contains
$01$. The endpoint itself need not be in the section.

After deleting the excess $2e$ steps of the rival, the resulting
same-time comparison has a positive deficit $r$. The residue of the
cut value modulo $27\cdot3^r$ determines the entire offset. Combining
the exclusion set with $e=3,4,5$ leaves two prefixes, both of length
ten and each adding one visit. Only the cut value $9x+10$ cancels it.
For larger $e$ the two earlier bounds on the price of time suffice.

For equal positive $j$-th index images and equal balances the bound
reads $243b\ge1024a+611$ for distinct starts $a,b$, with spacing on
the path from $27a+20$. It is attained for $j=2$ at the pairs
$(14629+31104m,61649+131072m)$ for all $m\ge0$.
[Proof and relation to Lee and Leen](../research_directions/return-rivals-2026-12-13/README.md) ·
[Lean prefix test](../lean/Collatz/ArrivalScreen.lean) ·
[Sharp theorem](../lean/Collatz/TenSteps.lean) ·
[Indices](../lean/Collatz/EqualReturns.lean).

## A sharp comparison without equal balance

Let $S=20+27\mathbb N$, $T$ the one-division shortcut, $L$ the
first return to $S$ or 1 and $\tau_j$ the accumulated shortcut
time of $j$ jumps. Given $x,y\in S$, compare words of lengths
$t,u$ with $T^t(x)=T^u(y)$ and equal numbers of visits to $S$
at positive times up to and including the endpoint. Require at
least two rises before the first fall and between consecutive
falls from $x$. The other word is arbitrary.

**Theorem.** At $r\ge3$ extra rises from $y$,
$$
 u\ge t+r+5,\qquad 3^r(y+1)\ge2^r(32x+35).
$$
Equality in either is equivalent to equality in both. For the
given spacing and starts, a match with $r$ extra rises at
$u=t+r+5$ occurs exactly when the size equation holds and the
word from $x$ begins with $110$ and contains $01$ after that
block. If $y<x$, necessarily $r\ge9$. In particular $u-t\ge14$.

**Proof.** Remove the first $u-t$ steps of the rival. If the
remaining suffix is short of $s$ rises, dominance and visit
equality give $s\ge1$. With $f=u-t-r$ extra falls the prefix
contains $f-s$ falls. It must reach at least $3^s x\ge141$.
All its shifted inputs are at least 28, yielding
$(56/29)^f x\le(3/2)^r(y+1)$. This proves strictness for
$f\ge6$. For $f\le5$ keep only the final eight prefix steps,
padding on the left by halvings if needed. At least $s+3$ rises
occur there. Thus the last eight input bits determine the
endpoint modulo $27\cdot3^s$, enough to recover the displacement
of the suffix. Only two cases survive the earlier exclusions.
Both rule out padding. One adds a visit that cannot be removed,
the other yields $f=5$ and the claimed equation. The reverse
construction takes $r$ rises then $01010$ to $9x+10$ and uses
the two-deficit comparison. The
[full proof](../research_directions/unequal-returns-2026-12-13/README.md)
also excludes $r<3$ at smaller starts.

**Exact threshold.** Let $j\ge0$, $R\ge1$ rational and $d\ge0$.
For every cutoff $N$ there exist $x,y$ as above, $y>N$,
$t=\tau_j(x)$, $u=\tau_j(y)=t+d$ and $L^j(x)=L^j(y)\in S$
with $(x+1)/(y+1)>R$ if and only if
$$
                   j\ge2 \quad\text{and}\quad (3/2)^d>243R .
$$
At $j=0$ the starts would be equal. On the spaced path, rises from $S$
give residues 17 and then 26. A fall leads to 22 or 13 and the next
rise returns to $S$. Spacing forces this rise and also the next one
whenever present. Each jump thus uses one fall, so the larger path is
locally least by [the one-fall theorem](../lean/Collatz/CleanReturn.lean).
This rules out $j=1$. The numerical bound follows by $r\le d-5$. For sufficiency take $t=3j+1$,
$r=d-5$ and solve $2^rw\equiv21\bmod27$,
$3^rw\equiv-125\bmod 2^{t+5}$ with arbitrarily large $w$.
Then $y+1=2^rw$, $32x+35=3^rw$. The reference word $(110)^j1$
makes exactly $j$ visits and matches by the converse above.
At $R=1$ the threshold is $d=14$. For the index map use the
ratio $(9i+7)/(9k+7)$ with automatic positivity of the common image. See
[all jump counts in Lean](../lean/Collatz/SpacedReturns.lean) and the
[eight checks](../lean/spaced_returns_verification.txt).

[Lee](https://zenodo.org/records/24912676/files/CSFS_P1_v1.0.pdf)
and [Leen](https://zenodo.org/records/23268751/files/collatz-synchronization-rates.pdf)
supply relevant repeated-word and synchronization comparisons.
Here the section visit count is fixed while both shortcut duration
and rise count may vary. This constrains competing sources. It does
not increase the known exponent of forward growth.

[Fixed surplus](../lean/Collatz/RiseLaw.lean) ·
[Arbitrary returns](../lean/Collatz/ReturnChain.lean) ·
[Threshold in both coordinates](../lean/Collatz/ReturnRatio.lean) ·
[Lean checks](../lean/return_ratio_verification.txt).

## Agreement delayed past the second return

Impose $L^2(x)\ne L^2(y)$ on the preceding comparison at return $j$.
Then, uniformly in the cutoff on $y$, the exact existence criterion
for rational $R\ge1$ is
$$
   j\ge3,\qquad (3/2)^d>3^7R .
$$
Thus for $y<x$ the threshold increases from 14 to 19 steps. This
also holds on $F$ with the shifted ratio $(9i+7)/(9k+7)$.

With $r$ extra rises the new bounds are $d\ge r+7$ and
$3^r(y+1)\ge 2^r(128x+167)$. Equality in time forces agreement
by jump three. At eight or more extra falls the preceding product
estimate suffices. Otherwise the [digit theorem](rational_digits.md)
fixes $s+3$ endpoint digits from ten steps, where $s$ is the
rise deficit after cutting the first $d$ steps. A kernel-checked
table with a decreasing bound on remaining falls leaves just two
candidates, 807 and 815 modulo 1024. The proof tracks the jump
number by subtracting the shared remaining visits.

Sharpness uses $3^rw=128x+167$, $2^rw=y+1$ and the word
$1110\,1110\,(110)^{j-2}1$ from $x$. After eight steps the
shift by five from [Stérin and Woods, Example 47](https://arxiv.org/abs/2007.06979v4)
gives $2^{15}(T^8x+5)=3^{r+6}w+146673$. Prescribing the low
$3j+10$ bits of the right side, together with $2^rw\equiv21\bmod27$,
produces arbitrarily large examples. Their first common landing is
always the third. At fixed $d$ these comparisons give no improvement
to the one-orbit growth bound.

[Proof and comparison](../research_directions/unequal-returns-2026-12-13/LATER.md) ·
[Lean](../lean/Collatz/LaterRatio.lean) ·
[27 checks](../lean/later_ratio_verification.txt).
