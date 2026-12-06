# Exact densities for expanding bursts with delayed contraction

## 1. Scope

The named subclass has R nonempty expanding-phase lists. Every run is
at least two, and the last run in each list is at least three. Each
nonfinal burst has exactly one alternating 10 pair; the final burst
has q>=4 pairs. The full affine word must descend below its original
input, using its exact cutoff.

The independent arithmetic proof assigns every admitted input minimum
raw burst count R and exact frozen hierarchy tier M, the total number
of phases. Consequently the part with R=3 and M>=4 is entirely new
relative to the cycle-9 public selector. The part with R>=4 is outside
the fixed-three selector, including its S_3 fallback, and is covered
by the input-derived adaptive selector. This last inclusion uses the
proved bit-length inequality B>=R+2, not an unbounded search over R.

This note gives natural densities for those named subsets. Their
densities are lower bounds for the corresponding public gains. It
does not assert existence of a natural density for an entire generic
or adaptive selector.

## 2. Counting phase groups

Let S be the total number of odd bits in the expanding phases and M
their total number. Necessarily M>=R and S>=2M+R. The cuts partitioning
the M phases into R nonempty lists can be chosen in
binomial(M-1,R-1) ways. For each cut pattern, subtract two from every
run and one additional unit from each of the R terminal runs.
Distributing the remaining S-2M-R units among M runs gives

\[
N(S,M,R)=\binom{M-1}{R-1}\binom{S-M-R-1}{M-1}.
\tag{1}
\]

The prefix through the final expanding phase includes R-1 single-pair
tails. It has length S+M+2(R-1) and S+R-1 odd bits. For a final tail q,
the complete multiplier is

\[
\frac{3^{S+R-1+q}}{2^{S+M+2(R-1)+2q}}.
\]

Define q_0(S,M,R) as the least integer q>=4 for which this ratio is
strictly below one. Its computation is independently bounded:
q=2S contracts since

\[
2^{-M}(27/32)^S(3/4)^{R-1}<1.
\]

Exact binary search therefore suffices. The canonical cylinder depth is

\[
K_0=S+M+2(R-1)+2q_0.
\tag{2}
\]

For fixed R and any phase-count floor M_0, the named accepted set has
density

\[
D_{R,M_0}=\sum_{S\ge3R}
\sum_{M=\max(R,M_0)}^{\lfloor(S-R)/2\rfloor}
N(S,M,R)\,2^{-K_0(S,M,R)}.
\tag{3}
\]

An empty inner range contributes zero. Summing (3) over R>=4 gives the
adaptive subset's density. Its exact frozen tiers already exceed three.

## 3. Why nesting and cutoffs do not invalidate the sum

Fix all phase lists. Increasing the final q extends the same parity
word, so its cylinders are nested in the one at q_0. A smaller q has
noncontracting slope and positive offset and cannot descend. At q_0,
the exact affine cutoff excludes only finitely many members of its
cylinder; every larger member is accepted. Larger compatible q can
only recover some of these finite exceptions.

The burst decomposition is determined by the parity word. Inside an
expanding list the next odd run is at least two; a tail has odd runs
of length one. A nonfinal tail has exactly one pair followed by the
next expanding list, while a final canonical tail has at least four
pairs. Distinct phase groups therefore have prefix-incomparable
canonical words. This remains true across different values of R.

Every canonical word avoids 00. For a length cutoff k, there are only
finitely many canonical words of length at most k. Every longer one
is contained in the finite union of k-bit parity cylinders avoiding
00. That union has density at most

\[
(3/4)^{\lfloor k/2\rfloor},
\tag{4}
\]

because each disjoint pair of parity bits has at most three allowed
values. The unique parity-cylinder property gives each such k-bit
word measure 2^-k on positive integers.

Equation (4) makes the omitted upper natural density tend to zero,
so the disjoint cylinder union has natural density equal to its sum.
The finitely many short groups contribute only finitely many cutoff
exceptions; all remaining exceptions lie in the same small prefix
union. Thus the entire exception set has upper natural density zero.
This argument justifies (3) and its infinite R sum. A countable union
of finite exceptions was not assumed negligible without proof.

## 4. Rigorous numerical tail bounds

The exact comparison 3^12>2^19 strengthens the necessary final-tail
bound. Contracting slope gives

\[
19(S+R-1+q)<12(S+M+2R-2+2q),
\]

hence 5q>7S-12M-5(R-1). Since 2M<=S-R,

\[
5q>S+R+5.
\tag{5}
\]

For omitted S>L and R>=A, every final q is therefore at least

\[
Q_{L,A}=\max\left(4,\left\lfloor\frac{L+A+6}{5}\right\rfloor+1\right).
\tag{6}
\]

Mark each expanding odd step by z while retaining its parity-cylinder
weight. A phase list with all runs>=2 and last run>=3 has generating
function

\[
F(z)=\frac{z^3}{16(1-z/2-z^2/8)},
\qquad F(4/3)=4/3.
\]

R such lists and their R-1 one-pair separators have generating function
4^{-(R-1)}F(z)^R. Its value at 4/3 is 4/3^R. Summing from R=A to R=H
gives moment

\[
J_{A,H}=6/3^A-6/3^{H+1},
\]

and with no upper bound J_(A,infinity)=6/3^A. Nonnegative coefficients
therefore bound the entire omitted density by

\[
0\le D-D^{S\le L}
\le J_{A,H}(3/4)^{L+1}4^{-Q_{L,A}}.
\tag{7}
\]

Ignoring a restriction M>=M_0 only enlarges this upper bound. For a
single R, the prefix factor simplifies to 3^(1-R)(3/4)^L. For all R>=4
it is (1/18)(3/4)^L. All calculations in the implementation use exact
integers and fractions. Displayed decimal interval endpoints are
rounded outwards.

The finite sums use the common denominator 2^(6L). Indeed q_0<=2S,
M<=(S-R)/2, and R<=S/3 imply K_0<6S. No floating-point comparison
decides a coefficient, cutoff, tail count, or interval endpoint.

## 5. Controls and reproduction

For R=1, equation (1), the canonical tail, and every finite sum reduce
exactly to the independently implemented cycle-7 terminal-ladder count.
For R=3,S=11,M=4 there are three distinct groups, each with q_0=4 and
depth27. They already contribute 3/2^27 to strict fixed-three coverage.
For R=4,S=12,M=4 the unique group has q_0=5 and depth32; it contributes
1/2^32 to strict adaptive coverage above fixed three.

The tests compare (1) with literal small phase-list enumeration, compare
binary thresholds with independent linear inequalities, check the
one-burst specialization, and verify exact interval refinement and the
small coefficients above. These finite checks support the implementation;
equations (1)–(7) supply the parameter-wide proof.

Reproduce from the repository root:

```sh
python3 -m unittest -v collatz_ordinal.multi_burst_density.test_density
python3 -m collatz_ordinal.multi_burst_density.experiments
```

`results.json` contains exact rational enclosures through S=256, their
outward-rounded decimals, and coefficient controls. The computation
counts symbolic parameter classes and does not sample integer orbits.

The tier and adaptive-inclusion premises are independently proved in
[the arithmetic report](../multi_burst_arithmetic/RESULTS.md) and
[the parser report](../multi_burst/REPORT.md). Density does not remove
the infinite even-endpoint obstruction or prove universal coverage.
