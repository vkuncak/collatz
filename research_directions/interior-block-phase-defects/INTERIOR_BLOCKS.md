# Separated switches inside a prescribed retained carry cell

## Result and scope

The proposed next lemma was that a prescribed interior real cell, together
with a small auxiliary congruence, might correlate separated blocks strongly
enough to exclude its required numerator. The theorem below refutes that
lemma for the explicitly stated relaxation. The earlier switch example in
the report occupied the wrong real cell. Here **every endpoint in the
predeclared central third** admits a switch family inside its own half-unit
cell, with the same actual prefix, horizon, total, and candidate's exact
backward suffix. The numerators cover every residue modulo an auxiliary
integer coprime to six, with an explicit budget allowing that integer to
grow linearly with the number of remaining odd steps.

This is a proved obstruction to a proposed selector, not a new residual
exclusion. The full numerical source `z` and original target `N` are used
throughout. The constructed words retain the complete **observed prefix**
source cylinder; they do not impose the remaining dyadic source bits.
Their real endpoints are close to `Y`, not asserted to equal `Y`.
The actual-source middle-membership problem therefore remains open.

The proof combines the established sharp extrema and small-step
interpolation with a new placement of the separated switches. It does not
derive a second inequality by changing a comparison center.

## 1. Fixed notation and the predeclared cells

Use the report's residual data

\[
L=2\cdot3^r+1,\quad N=2^L-1,\quad
z=\frac{3^{L+2}+c_r}{2^{6+b}},\quad
T_0=L+6+b,
\]

where `H=(3^(L+2)+c_r)/64`, `b=v2(H)`, and `z=H/2^b`;
`c_r=13` for even `r` and `29` for odd `r`. Retain `r>=4`,
`Gamma_0>1`, and the original-target
barriers

\[
U_i=\lfloor(L+i+2)\log_2 3\rfloor-T_0.
\]

Fix an actual surviving prefix through odd checkpoint `p`, with valuation
total `t`, endpoint `x`, and complete source precision `t+1` bits. Set

\[
n=\lfloor17L/8\rfloor,\quad s=U_n,\quad
m=n-p,\quad u=s-t,\quad
\Lambda=\frac{3^m}{2^u}=\frac{\Gamma_n}{\Gamma_p},\quad
\Gamma=\Gamma_n\in(1,2).
\]

The original target remains `N`; it is not reset to `x`. Let

\[
A=\mathcal B(m,u)/2^u,\qquad
a=1+\Lambda,\qquad
c=\frac{\Gamma(7k-1)}3,\qquad W=A-c-a.
\]

The central-third endpoints are the odd integers `Y>=N`, `3` not dividing
`Y`, satisfying

\[
a+W/3\le Y-\Lambda x\le a+2W/3. \tag{1}
\]

For the finite benchmark, `p=16`, `k=9`, and `r` is `4` or `5`. Before
examining any approximation or congruence scores, we chose the first,
lower median, and last eligible `Y` in (1). Here “lower median” means list
index `floor((count-1)/2)`. The exact selected integers are saved in the
receipt; their original carry indices are

| Parameter | Eligible central endpoints | Selected original carry indices |
| --- | ---: | --- |
| `r=4` | 12 | `19, 26, 35` |
| `r=5` | 46 | `70, 103, 137` |

The candidate suffix is constructed from `Y` by the report's inverse rule

\[
\begin{array}{c|rrrrrr}
Y\bmod9&1&2&4&5&7&8\\\hline
\text{inverse valuation}&2&3&2&3&4&5
\end{array}.
\]

After `k` inverse steps this gives an exact positive odd source `Z`,
chronological suffix word `V`, total `v`, and numerator `C_V`, with

\[
2^vY=3^kZ+C_V. \tag{2}
\]

Every backward state is at least its successor and at least `N`; it is
not divisible by three. Its reverse totals obey `2j<=v_j<=5j`, so
`s-v_j<=U_(n-j)`. These are complete actualness, height, and coefficient
guards for the **candidate's** suffix. A nearby formal word with endpoint
`X!=Y` has the same suffix word, but its formal suffix starting value is
not asserted to equal `Z` or to be an integer.

## 2. The cell-local saturation theorem

**Theorem.** In the fixed setting above, suppose

\[
U_p-t\ge1,\quad q\ge1,\quad k\ge1,\quad
m\ge2q+7k+1,\quad
W>\max\{12\Lambda,2\Gamma q\}. \tag{3}
\]

For every `Y` in (1), there is a family of `2^q` distinct positive formal
valuation words with all of the following properties:

1. Each word has length `n`, total `s`, the prescribed actual `p`-prefix,
   and the fixed candidate suffix `V` from (2).
2. Every cumulative position satisfies `S_i<=U_i`, and every formal
   checkpoint, evaluated from the full prescribed source `z`, is above
   the original `N`.
3. Every word retains the complete prefix source congruence modulo
   `2^(t+1)`, including its terminal oddness bit, and the fixed suffix's
   ternary numerator congruence modulo `3^k`.
4. Writing `X=(3^n z+B_n)/2^s` for its formal endpoint,

   \[
   0\le X-Y<\frac\Gamma6+
       2\Lambda\left(1-\left(\frac89\right)^q\right). \tag{4}
   \]

   In particular, if `Lambda<=1/12`, the entire family lies in the
   **same prescribed cell** `[Y,Y+1/2)`.
5. For every positive integer `M` coprime to six with `M<=q+1`, the
   numerators cover every residue modulo `M`. Consequently at least one
   member satisfies

   \[
   B_n\equiv 2^sY-3^nz\pmod M. \tag{5}
   \]

The full source congruence modulo `2^(s+1)` and exact equality `X=Y` are
not among the conclusions. At most one switch pattern can satisfy that
full source congruence.

### Proof: reserve the separated blocks without leaving the band

Immediately after the actual `p`-prefix reserve `q` pair slots. The base
choice in each slot is `(1,2)`, and the alternative is `(2,1)`. Both have
length two and total three. Starting slack at least one makes both choices
feasible at the first position, and every two barrier increments supply
at least three units. Thus every choice respects the barriers, and all
patterns end at the same cumulative position `t+3q` at checkpoint `p+2q`.

Fix the base pair prefix `(1,2)^q` for now. The missing middle, before
the candidate suffix, has length

\[
\ell=m-2q-k
\]

and total `u-3q-v`. It is feasible. Indeed

\[
u\ge\lfloor m\log_2 3\rfloor,
\]

and `3^(2q+7k)>2^(3q+11k)` follows from `3^2>2^3` and
`3^7>2^11`. Since `m>=2q+7k`, this gives

\[
u-m\ge q+4k\ge q+v-k,
\]

or `u-3q-v>=m-2q-k`. The suffix has its terminal barrier because
`v>=2k>=U_n-U_(n-k)`. The fixed prefix and suffix therefore satisfy all
joining feasibility conditions for the formal extrema.

For the lower extremum, let `rho=(8/9)^q`. The pair block has numerator
`5(9^q-8^q)`. The minimal intervening middle has numerator
`3^ell-2^ell`, and the suffix offset `F_V=C_V/2^v` is less than one.
Consequently the total offset after the original `p`-prefix is

\[
\begin{aligned}
G_-&=5\Lambda(1-\rho)
  +\Lambda\rho\bigl(1-(2/3)^\ell\bigr)+F_V\\
&<1+5\Lambda.
\end{aligned} \tag{6}
\]

The lower endpoint of (1) is `1+Lambda+W/3`; `W>12Lambda`
therefore places every prescribed `Y` strictly above this lower extremum.

For the upper extremum, start with the original unrestricted maximum
offset `A`. Fixing the pair prefix changes at most the first `2q`
noninitial coordinates. The suffix changes only the last `7k-1`
coordinates: at every earlier unknown coordinate the sharp maximum is
still its barrier. These two sets are disjoint by (3). Every original
noninitial summand is strictly less than `Gamma/3`. Hence the new maximum
obeys

\[
G_+>A-\frac\Gamma3(2q+7k-1)=A-c-\frac{2\Gamma q}3. \tag{7}
\]

The upper endpoint of (1) is

\[
a+2W/3=A-c-W/3.
\]

Thus `W>2Gamma q` places every prescribed `Y` strictly below this maximum.
This proves that the **same selected carry cell** remains available after
the slots are reserved; no favorable replacement cell is selected later.

### Proof: interpolate only the remaining middle

Apply the report's monotone interpolation to the unknown coordinates
strictly after `p+2q` and before `n-k`, keeping the base pair slots fixed.
Starting from the maximum, lower positions in chronological order. Each
unit decrease changes the endpoint by

\[
3^{n-1-i}2^{S_i-1-s}
 \le3^{n-1-i}2^{U_i-1-s}<\Gamma/6. \tag{8}
\]

Both extrema bracket `Y`, so stop at equality or immediately before
passing below it. The resulting base word has

\[
0\le X_0-Y<\Gamma/6. \tag{9}
\]

All fixed positions, total, and barriers remain unchanged. Formal
original-target height guards follow because its full-source affine
checkpoint has coefficient `Gamma_i>1` relative to `N+1`, with positive
offset. This is an ordinary real calculation from `z`, not an assertion
that the formal checkpoint is an odd integer.

### Proof: switch and saturate inside that cell

Switching slot `j`, starting with `j=0`, changes the full numerator by

\[
\Delta_j=2^{t+3j+1}3^{n-p-2j-2}. \tag{10}
\]

Later positions are unchanged, so different switches add exactly. Their
normalized total is

\[
2^{-s}\sum_{j=0}^{q-1}\Delta_j
 =2\Lambda\bigl(1-(8/9)^q\bigr)<2\Lambda. \tag{11}
\]

Equations (9)–(11) prove (4). If `Lambda<=1/12`, then
`Gamma/6<1/3` and the switch diameter is less than `1/6`, giving the
strict half-unit cell bound.

Every `Delta_j` is a unit modulo an `M` coprime to six. Starting with
the zero subset sum, adjoining a unit increment changes the current set
`E` into `E union (E+Delta_j)`. If a proper nonempty set failed to grow,
it would be invariant under a translation that generates the entire
additive cyclic group, a contradiction. Hence at least `M-1` switches
cover all residues. Adding the fixed base numerator proves (5).

The prefix is unchanged and contains its terminal odd checkpoint, so
its source cylinder modulo `2^(t+1)` is unchanged. Directly, every switch
increment is divisible by `2^(t+1)` and by `3^k`. Equation (2) ensures
that the required numerator has the same fixed-suffix congruence.

Finally, if two patterns first differ at slot `j`, the valuation of
their numerator difference is exactly `t+3j+1`; all later increments
have strictly larger valuation. This is below `s+1`, so two distinct
patterns cannot both satisfy the full source congruence. This proves
distinctness and the final scope assertion. QED.

## 3. An explicit linearly growing modulus budget

The sharp, data-dependent budget is

\[
q\le\left\lfloor\frac{m-7k-1}{2}\right\rfloor,
\qquad q<\frac{W}{2\Gamma},
\qquad W>12\Lambda. \tag{12}
\]

With `q=M-1`, this applies to each auxiliary modulus individually. A
fixed finite list of congruences is covered simultaneously by applying
the theorem to their least common multiple, provided that integer also
satisfies (12).

There is a simpler conservative bound without a rotation sum. Every
noninitial maximum summand exceeds `Gamma/6`, so

\[
A>\Lambda/3+\Gamma(m-1)/6,
\quad
W>\Gamma(m-14k+1)/6-1-2\Lambda/3.
\]

Using `Gamma>1` and `Lambda<Gamma` gives

\[
\frac{W}{2\Gamma}>\frac{m-14k-9}{12}. \tag{13}
\]

**Corollary.** Suppose `Lambda<=1/12` and `m>=14k+12`. Every `M`
coprime to six satisfying

\[
1\le M-1\le\left\lfloor\frac{m-14k-9}{12}\right\rfloor \tag{14}
\]

admits the conclusion of the theorem in every central cell. Indeed (13)
gives the width budget, (14) implies the disjointness/length budget, and
the preceding lower bound gives `W>1>=12Lambda`. For fixed `k`, moduli
of order `m` are therefore permitted. This is a sufficient range; it
does not claim optimality or obstruction to larger moduli.

### A certified infinite residual parameter class

The hypotheses are not limited to an arbitrary source cylinder. One
explicit infinite class is

\[
r=4+2^{54}j,\qquad j=0,1,2,\ldots. \tag{15}
\]

Write `r=2v`. The report's checkpoint isometry says that congruence of
`v` modulo `2^53` gives congruence of the unnormalized checkpoint `H`
modulo `2^53`. At `r=4`, `b=1`; hence (15) retains `b=1` and `z`
modulo `2^52`. It therefore retains the actual sixteen-step prefix

`(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1)`,

whose total is `51`. These finite source bits determine the complete
prefix, including the terminal oddness bit. Its coefficient and height
guards hold at `r=4`, as checked directly, and only improve as `L`
increases: with fixed `b` and prefix, each coefficient is multiplied by
`(3/2)^(L-163)`. At checkpoint `16`, `Gamma_p=3^181/2^221>24` already
at `r=4`; hence `Lambda=Gamma/Gamma_p<1/12` throughout the class.

For fixed `k=9`, `m` tends to infinity in (15), so (14) permits a
linearly growing modulus on a certified infinite residual family. The
enormous step of the progression is a precision cost, not an assertion
that the class is computationally convenient or dense.

## 4. Exact finite controls

Run `python3 check_interior_blocks.py` from any working directory. The
driver derives the residual sources independently, replays their canonical
prefixes and the sixteen actual odd transitions, constructs the six
predeclared cells, and builds their exact inverse suffixes.

| Parameter | `n,s` | Retained prefix bits | Exact maximum `q` from (12) | Explicitly tested auxiliary moduli |
| --- | --- | ---: | ---: | --- |
| `r=4` | `346,639` | 52 | 28 | `5,7,11,29` |
| `r=5` | `1034,1919` | 36 | 111 | `5,7,11,29,35,77,109` |

Thus the theorem covers every coprime `M<=29` for the displayed `r=4`
cells and every coprime `M<=112` for `r=5`. The receipt explicitly
constructs witnesses for the listed moduli, rather than claiming an
enumeration for all moduli in those theorem ranges.

The 33 cell/modulus controls use exact integers and rational arithmetic.
For each, the receipt saves the full base word, suffix, switch mask,
required numerator, exact diameter, interpolation changes, and three
sample words: zero switches, the required-residue witness, and all
switches. It verifies the affine numerator in two independent orders and
directly evaluates every formal checkpoint from the full source to check
the original target. Every saved sample has `0<X-Y<1/2`, and every saved
sample fails the full source congruence. This is not labelled an actual
surviving word.

For orientation, the required-residue witnesses have these endpoint gaps
(all displayed intervals have width `10^-12`):

| Parameter, carry | Interval containing `X-Y` |
| --- | --- |
| `r=4,J=19` | `(0.054587013798, 0.054587013799)` |
| `r=4,J=26` | `(0.088115860695, 0.088115860696)` |
| `r=4,J=35` | `(0.071020549207, 0.071020549208)` |
| `r=5,J=70` | `(0.049297605741, 0.049297605742)` |
| `r=5,J=103` | `(0.141197391885, 0.141197391886)` |
| `r=5,J=137` | `(0.088328520396, 0.088328520397)` |

Different congruence witnesses can differ by much less than the shown
decimal precision. Their actual source precision is computed from the
valuation of `B_n-(2^sY-3^nz)`. The `r=4` required-residue witnesses
match `52`, `55`, `58`, or `64` source bits; the `r=5` witnesses match `36`
or `37`. These figures are properties of the saved representatives, not
a claimed maximum for all patterns or a new uniform precision estimate.

The driver completed **94,662 assertions** in the final recorded run,
including the boundary-modulus controls `M=29` at `r=4` and `M=109`
at `r=5`.
The detailed receipt is `interior_blocks_receipt.json` and includes the
driver hash. The separate `compare_shared_benchmark.py` check completed
**402 assertions**, establishing exact agreement with all six common
benchmark endpoints, their sources, targets, prefix data, suffixes, middle
lengths/totals, and required middle numerators. It also checked all 99 saved
sample precisions in two other ways: inversion of the complete source
congruence and actual forward replay to the first differing parity bit.
Its receipt is `shared_benchmark_comparison.json`. The common benchmark
is not an input to the construction.

## 5. What this changes in the plan

The following candidate lemma is false under its stated relaxed premises:

> A central retained carry cell, the actual prefix cylinder, the fixed
> candidate suffix, exact length/total, all coefficient and original-target
> guards, and a coprime auxiliary modulus within (12) suffice to exclude
> the required numerator by those congruence and real-cell tests.

The new point is the conjunction: the modular witnesses now occupy the
**prescribed** cell rather than an unrelated narrow interval. Increasing
the auxiliary modulus within a linear budget does not repair that selector.

The theorem leaves several materially stronger premises untouched:

- exact equality with the prescribed carry endpoint;
- the complete dyadic source congruence, or a substantially deeper actual
  prefix that makes this particular cell infeasible;
- restrictions on intermediate integer states beyond the formal barriers;
- larger or differently structured moduli outside the proved budget;
- an arithmetic relation linking separated blocks to the unexposed bits
  of this particular residual source.

The switches themselves have a triangular dyadic structure: later ones
cannot repair the earliest mismatched source bit. Thus the next estimate
must exploit that prescribed source information rather than only add a
small coprime congruence to the real cell. The parent benchmark's finite
prefix-exclusion calibration can measure when additional actual bits
defeat these models, without feeding those outcomes back into cell choice.

No central-cell exclusion, uniform residual descent, or universal integer
coverage is claimed here.

## Established dependencies

- `research_report/sections/residual_bridge_problem.tex`: critical extrema,
  exact middle membership, and the guarded inverse suffix construction.
- `research_report/sections/residual_parameter_appendix.tex`: small-step
  interpolation and the parameter/source precision isometry.
- `research_report/sections/separated_block_moduli.tex`: pair increments,
  their exact diameter, and elementary subset-sum growth.
- `research_directions/tree-approximation-plan/PLAN.md`: the central-third
  milestone and the requirement to retain the original source and target.

The cell-local placement, explicit reservation budget, growing-modulus
corollary, and the six-cell controls are the results of this round.
