# Actual order rigidity and the limits of finite return types

Date: 8 December 2026. Baseline: merged PR #29, main at
`2276b243f2dfa5555e2abce3d4abfb1e8b108393`.

## Result and scope

On the retained linear horizon, the original multiplicative coefficients
determine the **entire strict order of the actual odd checkpoints**. In
particular all these states are distinct, and the necessary coefficient
sign changes from the preceding occupation theorem are genuine local
extrema of the selected near-target state subsequence.

This is a new specialization and consequence of the exact positive
Collatz product and the logarithmic-form estimate already invoked by the
report. It is not a new Diophantine estimate, a new general cycle theorem,
or an occupation upper bound. The proof does not assume that a return
is the first coefficient crossing.

The rank statement supplies distinctness for the selected actual states,
which was previously left as a separate premise in discussion of a
possible finite-phase argument. It does **not** supply phase coverage,
fixed prime support, nondegeneracy, or a contrary bound on the number of
returns. An exact two-type example below shows that arbitrarily many
actual turns and rigid state ranks do not force the number of return
types to grow. That example uses substitute sources, not the prescribed
residual source.

## 1. A finite-segment comparison lemma

Let `y_0,...,y_h` be actual positive odd Collatz checkpoints, with

\[
2^{a_i}y_i=3y_{i-1}+1,\qquad
a_i\ge1,\qquad S_i=\sum_{k=1}^i a_k.
\]

Fix a positive lower bound `N` and a positive integer `T`, and assume

\[
y_i\ge N\quad(0\le i\le h),\qquad S_h\le T.
\tag{1}
\]

For any constant `C>0`, write `gamma_i=C 3^i/2^{S_i}`. Its choice does
not affect comparisons between two coefficients.

The only non-elementary input is the previously imported Rhin estimate

\[
|u_0+u_1\log2+u_2\log3|\ge H^{-133/10},\qquad
H=\max(|u_1|,|u_2|)\ge2,
\tag{2}
\]

in its nonzero cases with integer coefficients. This is the statement
recorded as `approx:rhin` in
[arithmetic_approximation.tex](../../../research_report/sections/arithmetic_approximation.tex).
The report attributes it to Rhin through Siefken, Proposition 31, and
states the original-source access limitation. We retain that audited
input and do not represent the finite checks here as a proof or fresh
audit of it.

### Theorem 1. Exact pairwise order under a height budget

If (1) holds and

\[
\boxed{\quad (3N)^{10}\ge h^{10}T^{133},\quad}
\tag{3}
\]

then, for every `0<=i<j<=h`,

\[
\boxed{\quad
\operatorname{sgn}(y_j-y_i)
=\operatorname{sgn}\bigl((j-i)\log3-(S_j-S_i)\log2\bigr)
=\operatorname{sgn}(\gamma_j-\gamma_i).
\quad}
\tag{4}
\]

In particular the checkpoints are pairwise distinct.

**Proof.** Put `D=j-i` and `w=S_j-S_i`. Multiplying the actual step
ratios and taking natural logarithms gives

\[
\log\frac{y_j}{y_i}
=D\log3-w\log2+\varepsilon_{ij},\qquad
\varepsilon_{ij}=\sum_{k=i+1}^{j}
\log\left(1+\frac1{3y_{k-1}}\right).
\tag{5}
\]

Every summand is positive and strictly below `1/(3N)`, so

\[
0<\varepsilon_{ij}<\frac{D}{3N}
\le\frac{h}{3N}\le T^{-133/10}.
\tag{6}
\]

The form `Delta=D log3-w log2` is nonzero, because positive powers of
three and two cannot be equal. If `Delta>0`, (5) is positive. If
`Delta<0`, then `w>D>=1`, so `w>=2`. Positivity of the valuations gives
`D<=w<=T`; consequently (2), with height exactly `w`, gives

\[
|\Delta|\ge w^{-133/10}\ge T^{-133/10}>
\varepsilon_{ij}.
\]

Thus (5) is negative. This proves (4), including the strict comparison
when the budget (3) is an equality. The case `w=1` can occur only with
`D=1`, when the coefficient is expanding and the elementary case above
already applies. QED.

The same argument applies to a guarded subsegment starting at any
checkpoint. It charges that segment's full odd count and division total;
it does not reset the original target. Without an adequate height
condition, coefficient contraction need not give a strict state decrease:
the actual step `1 -> 1` has valuation two and coefficient `3/4`.

## 2. The budget holds throughout the retained research horizon

Retain the exact source contract from
[INTERRUPTED_ENVELOPES.md](../../switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md):

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,\\
n=\lfloor17L/8\rfloor,\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\kappa=\log_2 3,\\
\Gamma_i=3^{L+i+2}/2^{L+7+S_i},\quad
\delta_i=U_i-S_i,\quad
\theta_i=\{(L+i+2)\kappa\}.
\end{gathered}
\tag{7}
\]

The certified sixteen-valuation prefix, original descent target, and all
original-target guards remain in force. For statements about loss failure
or a central-band survivor, retain every additional feasibility, critical
total, endpoint, and band hypothesis of that contract. No suffix is fixed.

### Corollary 2.1. Order rigidity of every guarded prefix

Suppose the actual prefix from `z` has length `h<=n` and obeys all the
original barriers `S_i<=U_i` through `h`. Then every pair of its odd
checkpoints satisfies (4) with `gamma_i=Gamma_i`.

**Proof.** Here `L>=163`. The barriers give `Gamma_i>1`; the positive
affine source contribution therefore gives `y_i>2^L>N`. Equivalently,
these guards follow from the retained original-target convention. The
source contribution itself can be checked directly at index zero:

\[
\frac{z}{\Gamma_0}
=2^L\left(1+\frac{13}{3^{L+2}}\right)>2^L,
\]

and `y_i/Gamma_i` increases by the positive quantity
`1/(3 Gamma_(i-1))` at each odd step.

The exact comparison `3^5<2^8` gives `kappa<8/5`. Thus

\[
S_h\le U_h\le U_n
<(L+n+2)\frac85-L-7
\le4L-\frac{19}{5}<4L.
\tag{8}
\]

This estimate uses the declared `n=floor(17L/8)`; it is not asserted
for every longer horizon allowed by the separate guard equivalence.

The following entirely integral sufficient inequality holds for all
integers `L>=163`:

\[
N>L(4L)^{14}.
\tag{9}
\]

Indeed `2^134>163^15` is the base case of
`2^{L-29}>L^15`. The exact inequality `164^15<2*163^15`, and the
fact that `(1+1/L)^15` decreases with `L`, propagate it to every
larger integer. Hence
`2^L-1>2^{L-1}>2^28 L^15=L(4L)^14`.

Since `h<=n<3L`, (9) implies

\[
\frac{h}{3N}<\frac{L}{N}
<(4L)^{-14}<(4L)^{-133/10}.
\]

Apply Theorem 1 with `T=4L`. QED.

This is an application to the report's fixed horizon of its existing
logarithmic-form separation, combined with the positive product formula.
It neither proves that all barriers hold nor rules out cycles outside
this size-and-horizon range.

### Corollary 2.2. Exact rank order in slack and phase

Under Corollary 2.1, the order of all actual odd checkpoints is exactly
the lexicographic order of

\[
(\delta_i,\theta_i),\qquad 0\le i\le h.
\tag{10}
\]

In particular, at the selected shallow visits `delta_i<=3`, the four
slack levels have disjoint ranks; within a level the ordering is the
ordering of the irrational rotation phases `theta_i`.

**Proof.** The identity `log_2 Gamma_i=delta_i+theta_i`, with integer
`delta_i` and `0<theta_i<1`, proves the lexicographic comparison.
Distinct indices have distinct phases, since a nonzero integer multiple
of `kappa` is not an integer. Corollary 2.1 transfers that order to the
actual states. QED.

The valuation sums, and hence the slacks, are still those of the actual
word. This does not determine an itinerary from the phases alone or
provide a shortcut for computing the unknown actual word.

## 3. The survivor must have actual near-target extrema

Let `p=16`, `m=n-p`, `q=p+floor(3m/4)`, and select every exposed shallow
checkpoint

\[
p<i_1<\cdots<i_E\le q,\qquad \delta_{i_a}\le3.
\]

These actual states lie in `[N,17N)` by the preceding occupation theorem.
Set `V=0` for `E<=1`; otherwise let `V` count the changes of sign between
successive return coefficients

\[
\ell_a=(i_{a+1}-i_a)\kappa-(S_{i_{a+1}}-S_{i_a}).
\]

### Corollary 3. Necessary actual extrema, with distinct endpoints

For an actual feasible failure of the strict aggregate-loss test, and in
particular for an actual survivor of the retained critical central band,
the selected state subsequence has at least

\[
v_*(m)=\max\left\{0,\left\lfloor
\frac{16151369}{196308000000}m
-\frac{3004089041}{21812000000}\right\rfloor\right\}
\tag{11}
\]

strict local extrema. It has at least `floor(v_*(m)/2)` strict local
maxima and at least that many strict local minima. Every selected state,
and every ordered return with its starting state, is distinct.

**Proof.** The [span-variation theorem](../../switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md),
Theorem 3, gives `V>=v_*(m)` under exactly the stated loss-failure
hypotheses. Corollary 2.1 makes the sign of `ell_a` the sign of
`y_(i_(a+1))-y_(i_a)`. Each sign change is therefore a strict local
extremum of the selected subsequence. Maxima and minima alternate, so
each kind has count at least `floor(V/2)`. Pairwise distinctness follows
from Corollary 2.1. QED.

These are extrema of the **selected shallow-visit subsequence**. The
statement does not identify the same indices as extrema of the complete
odd trajectory. It does give a sufficient exclusion criterion: a
source-dependent upper bound below (11) on those selected actual extrema
contradicts loss failure. No such upper bound is proved here.

Distinctness now follows on this horizon instead of being an additional
premise. A unit-equation or finite-phase argument would still have to
supply the fixed-center and fixed-prime coverage, nondegeneracy, and a
quantitatively contradictory bound. Contracting return centers retain
their earlier sign issue. None of these remaining hypotheses follows
from the rank theorem.

## 4. Two return types can produce arbitrarily many actual turns

The mechanical cylinder from
[GENERIC_OCCUPATION_OBSTRUCTION.md](../../occupation-and-switch-extensions-2026-12-08/GENERIC_OCCUPATION_OBSTRUCTION.md)
already constructs substitute actual sources with many distinct near-target
visits. Its following consequence tests what the new rank theorem can
force without additional arithmetic of the prescribed source.

### Proposition 4. A rank-rigid two-type counterfamily

For every integer `L>=12`, put `N=2^L-1`, `h=floor(L/4)`, and

\[
S_i=\lfloor i\kappa\rfloor,\qquad a_i=S_i-S_{i-1}\in\{1,2\}.
\tag{12}
\]

There is a positive odd source `x` in `[2^L,2^(L+1))` whose first `h`
actual valuations are (12), all intermediate shortcut states stay above
`N`, and all `h+1` odd checkpoints are distinct and lie in `[N,5N)`.
Their order agrees exactly with their coefficient order. For the
selected checkpoints `y_1,...,y_h`, all coefficients lie in `(1,2)`
and the consecutive return words have **exactly two types**, `(1)`
and `(2)`. Nevertheless their number of strict local extrema is exactly

\[
\boxed{\quad
V_h=2\bigl(2h-\lfloor h\kappa\rfloor\bigr)
-2-\mathbf1_{\{a_h=1\}}
>2(2-\kappa)h-3.
\quad}
\tag{13}
\]

**Proof.** The complete terminal-odd source criterion gives one odd
residue `R_h mod 2^(S_h+1)` for the positive word (12). Because
`S_h+1<=2h<=L`, take `x=2^L+R_h`, choosing the representative
`1<=R_h<2^(S_h+1)`. This is an actual source in the stated interval.

As proved directly in the cited construction,

\[
y_i=\gamma_i x+F_i,\qquad
\gamma_i=3^i/2^{S_i},\qquad
\gamma_0=1,\quad1<\gamma_i<2\ (i>0),\quad
0\le F_i<2h/3.
\]

Consequently all odd checkpoints are above `N` and below `5N`. The
minimum in any intervening shortcut run is at least the smaller of its
odd endpoints, retaining all guards on the segment.

For `i<j`, the nonzero difference `gamma_j-gamma_i` has denominator
dividing `2^(S_h)`, so its absolute value is at least `2^(-S_h)`.
Moreover

\[
x|\gamma_j-\gamma_i|\ge2^{L-S_h}
\ge2^{2h+1}>2h/3>|F_j-F_i|.
\]

Thus state and coefficient differences have the same sign, elementarily,
and the states are distinct. This counterfamily needs no invocation of
(2).

The first three valuations are `1,2,1`. There cannot be consecutive
ones: a two-step sum of two would contradict `2kappa>3`. Write
`O=2h-S_h` for the number of ones in the whole length-`h` word. At
each actual state above one, valuation one gives a strict increase and
valuation two gives a strict decrease. In the return-sign word
`a_2,...,a_h`, each of its `O-1` isolated ones gives two sign changes,
except that a terminal one gives only one. Its first letter is two.
This proves the exact expression in (13). The strict lower bound follows
from `S_h<h kappa`. Both return types occur because `h>=3`. QED.

This is a new return-type and turning-count consequence of an existing
construction, not a new source family. The comparison target can be
restricted to the numerical values `L=2*3^r+1`, but `x` is **not** the
prescribed residual source `z_r`. No canonical path from `N` to `x`,
certified sixteen-valuation prefix, full research horizon, critical total,
or central terminal cell is asserted. Therefore this does not refute an
upper bound that uses those full prescribed-source hypotheses. It does
rule out deriving growing return-alphabet size, or a sublinear bound on
actual selected turns, from actualness, near-target guards, distinctness,
bounded coefficients, and the rank conclusion alone.

## 5. Verification

`verify_order_rigidity.py` checks the three integer certificates in the
uniform budget proof, exact large-integer controls on the budget,
positive-word source cylinders and all pairwise order comparisons, the
actual guarded `r=4` prefix up to its earlier barrier failure, and the
two-type family and exact turning formula. It records its actual finite
scope and hashes in `order_receipt.json`.

Uniform conclusions rest on the proofs above and the explicitly retained
published logarithmic-form input. The finite runs do not prove that
input, the actual cap-cover premise, a new occupation upper bound, or
the remaining central-band exclusion. Frozen receipts are unchanged;
no historical suite or Lean replay is claimed by this component.
