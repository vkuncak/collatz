# One source, two proposed evolutions, and the same obstruction in several coordinates

This note compares the actual residual source at $r=4$ with the archived
formal word `r4_J71_depth9_cross_branch`. It uses the repository at commit
`46d484dc99523c9af2bcb424ccb5f0e3d0482efb` and does not alter that repository.
The exact driver is `verify_comparative_trace.py`; its receipt is
`comparative_trace_receipt.json`. The driver pins the input receipt's SHA-256
and accepts a newer repository commit containing that same input. It locates
its containing checkout automatically or accepts `--repo PATH`.

## 1. What is being compared

There are three different objects which must not be conflated.

1. **An actual finite survivor.** A positive integer whose trajectory has not
   yet fallen below the chosen original target. It may descend later.
2. **A formal positive trajectory.** A chosen list of affine branch maps,
   evaluated at the prescribed source, without enforcing each parity choice.
   Its states can cease to be integers. Real inequalities may still hold.
3. **A hypothetical full counterexample.** A positive integer whose actual,
   parity-admissible trajectory never reaches 1. Neither finite evidence nor a
   formal word is such an object.

Here the actual source descends below its original target and reaches 1
after 1,306 original shortcut steps, while
the formal word ceases to describe that source very early. The purpose is to
locate exactly what each approach retains and what it forgets.

Set

\[
L=163,\quad A=L+2=165,\quad N=2^{163}-1,
\quad H=\frac{3^{165}+13}{64},\quad b=v_2(H)=1,
\quad z=H/2.
\]

The exact source values are

\[
N=11692013098647223345629478661730264157247460343807,
\]

\[
z=41476018459686942716312886954895524528467134183545302398730595465039785643077.
\]

The shortcut Collatz map sends $N$ to $H$ after 169 steps, using 165 odd
branches, and to the normalized odd source $z$ after $T_0=170$ steps.
The fixed residual objective is $n=\lfloor17L/8\rfloor=346$ odd steps.
Exact replay verifies this canonical prefix independently of its closed form.

For any valuation word $a_1,\ldots,a_j$, write

\[
S_j=\sum_{i=1}^j a_i,
\quad B_j=\sum_{i=1}^j3^{j-i}2^{S_{i-1}},
\quad X_j=\frac{3^jz+B_j}{2^{S_j}},
\quad F_j=\frac{B_j}{2^{S_j}}.
\]

These affine identities hold for formal words too. Actuality is an additional
condition: every $X_j$ must be an odd positive integer. The complete finite
source filter is

\[
z\equiv(2^{S_j}-B_j)3^{-j}\pmod{2^{S_j+1}}.
\]

The extra bit beyond divisibility by $2^{S_j}$ enforces oddness.

## 2. The first 16 odd steps agree; the seventeenth does not

Both words begin

\[
(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\qquad S_{16}=51.
\]

They reach the same odd integer

\[
x=X_{16}=792879803956922289055288197024718867445250439937537400333938596274057.
\]

The actual next valuations begin $(2,1,1,2,\ldots)$. The formal word instead
chooses $(1,1,67,3,\ldots)$. Thus it applies one division at the next odd
step, although $v_2(3x+1)=2$.

The formal seventeenth checkpoint is

\[
X^{\rm form}_{17}=(3x+1)/2
=1189319705935383433582932295537078301167875659906306100500907894411086.
\]

This is **an even integer**, exactly twice the actual seventeenth odd
checkpoint. It is still a genuine intermediate state of the actual shortcut
orbit: it occurs at residual shortcut time 52. The mistake is to declare that
state odd and start another odd branch there.

At residual time 53 the formal evolution therefore gives

\[
X^{\rm form}_{18}
=3567959117806150300748796886611234903503626979718918301502723683233259/2,
\]

while the actual orbit divides the preceding even integer by two. The formal
evolution has now left the integers. Calling checkpoint 17 itself
“nonintegral” would miss the first, more precise obstruction: its parity is
wrong.

### A useful general lemma: the denominator remembers the first wrong bit

Let the two formal shortcut branches be

\[
T_0(X)=X/2,\qquad T_1(X)=(3X+1)/2.
\]

Start from an integer and follow a binary word. Suppose the first wrong
parity choice is made at input time $h$. The states through time $h$
are the actual integer states. The wrong branch maps that integer to an odd
integer divided by two. Thereafter, if $X=p/2^d$ with $p$ odd and $d>0$,
then both possible branches have reduced denominator $2^{d+1}$:

\[
T_0(X)=p/2^{d+1},\qquad
T_1(X)=(3p+2^d)/2^{d+1},
\]

and both numerators are odd. Consequently

\[
\boxed{v_2(X_t)=h-t\quad(t>h).}
\]

For the J71 word, $h=52$. At its final time $s=639$, its reduced
denominator is $2^{639-52}=2^{587}$. The enormous denominator is a record
of the early parity error, not evidence that a new obstruction appears only
near the endpoint.

The driver verifies the lemma along this entire word and on all 126 binary
words of lengths 1 through 6 at each integer start from 1 through 32: 4,032
source/word pairs. These controls include both types of erroneous parity
branch. The proof above, rather than the finite controls, gives the general
statement.

## 3. Real coefficient, slack, and target score see the same growth

Define the original-source coefficient and the residual barrier by

\[
\Gamma_j=\frac{3^{A+j}}{2^{T_0+S_j}},\quad
U_j=\lfloor(A+j)\log_2 3\rfloor-T_0,\quad
\Delta_j=U_j-S_j.
\]

The driver obtains $U_j$ from the bit length of the integer $3^{A+j}$,
so no floating-point logarithm participates in a decision.

For original-target rational coordinates, use a separate symbol $\zeta_j$
for the affine additive coordinate, to avoid confusing it with the residual
source $z$:

\[
\rho_j=\Gamma_j^{-1},\qquad
\zeta_j=\rho_jX_j-N,\qquad
\mathscr D_j=\rho_j-\zeta_j/N.
\]

The exact bridge is

\[
\boxed{\mathscr D_j-1=\rho_j(1-X_j/N).}
\]

Thus the rational target-score test and direct comparison with $N$ agree
identically. They do not supply an independent parity test. They are
legitimate affine identities even when the proposed trajectory is formal.

The following real ratios are displayed to six decimal places; all decisions
and interval bounds are exact in the receipt.

| Odd index | Actual $S_j$ | Actual slack | Actual $X_j/N$ | Formal $S_j$ | Formal slack | Formal $X_j/N$ |
|---|---:|---:|---:|---:|---:|---:|
| 16 | 51 | 65 | about $6.78\cdot10^{19}$ | 51 | 65 | same |
| 17 | 53 | 65 | about $5.09\cdot10^{19}$ | 52 | 66 | twice actual checkpoint 17 |
| 19 | 55 | 66 | about $1.14\cdot10^{20}$ | 120 | 1 | 3.101788 |
| 214 | 429 | 1 | 3.250784 | 430 | 0 | 1.625392 |
| 215 | 430 | 2 | 4.876176 | 432 | 0 | 1.219044 |
| 216 | 435 | -2 | 0.457142 | 433 | 0 | 1.828566 |
| 337 | 668 | -43 | about $1.79\cdot10^{-13}$ | 620 | 5 | 50.254308 |
| 346 | 683 | -44 | about $1.07\cdot10^{-13}$ | 639 | 0 | 1.886664 |

Every formal checkpoint has $\Gamma_j>1$, nonnegative slack, positive affine
offset, $X_j>N$, and $\mathscr D_j<1$. Hence its real inequalities imitate
a survivor through all 346 checkpoints. Those facts do not restore actuality
after checkpoint 17.

The actual orbit remains above $N$ through odd checkpoint 215 and descends
at odd checkpoint 216. The first shortcut descent occurs **one division
earlier** than that odd checkpoint. Starting at original time 600, its ratios
are approximately

\[
4.876176\ →\ 7.314264\ →\ 3.657132\ →\ 1.828566
\ →\ 0.914283\ →\ 0.457142.
\]

Thus the first shortcut descent is at original time 604, residual time 434;
odd checkpoint 216 is at original time 605, residual time 435. The exact
first descended state is

\[
10689809365462761119416625494990808890617606762262<N.
\]

Continuing the exact integer replay reaches 1 at original shortcut time
1,306. This separate completion check justifies calling this example a
non-counterexample; descent alone would establish only the failure of the
chosen survival objective unless a minimal-counterexample hypothesis were
also imposed.

At checkpoint 216 the target score exceeds 1 by a number in

\[
(1.187506,1.187507),
\]

whereas the formal target score at its own checkpoint 216 remains below 1.
The real coordinates correctly describe each algebraic evolution; the source
filter tells us which evolution belongs to the prescribed integer.

## 4. Chronological approximation loses precision at exactly the same defect

The chronological coordinates are

\[
Q_j=B_j/3^j,\qquad t_j=2^{S_j}/3^j,\qquad t_jX_j=z+Q_j.
\]

They also give the explicit change from residual to original-target
coordinates:

\[
\rho_j=\rho_0t_j,\qquad
\zeta_j=\zeta_0+\rho_0Q_j,\qquad
\rho_0=2^{T_0}/3^A,\quad
\zeta_0=1+13\,2^L/3^A.
\]

For an actual odd checkpoint,

\[
v_2(Q_j+z)=S_j.
\]

For the formal J71 word, the precision initially behaves as follows:

| Formal checkpoint | Claimed $S_j$ | $v_2(X_j)$ | Actual precision $v_2(Q_j+z)$ |
|---|---:|---:|---:|
| 16 | 51 | 0 | 51 |
| 17 | 52 | 1 | 53 |
| 18 | 53 | -1 | 52 |
| 19 | 120 | -68 | 52 |
| 346 | 639 | -587 | 52 |

The apparent one-bit improvement at checkpoint 17 is the same wrong
oddness: $Q_j+z$ has one *more* factor of two than the claimed exact
valuation permits. After the wrong branch, the denominator lemma gives

\[
v_2(Q_j+z)=S_j+v_2(X_j)=52
\]

at every later checkpoint. Increasing the denominator $3^j$ of the raw
chronological approximant no longer improves its approximation to $-z$.

Nor can a dyadically integral completion repair this defect. If $c\in
\mathbb Q\cap\mathbb Z_2$, then for $S_j>52$,

\[
v_2(Q_j+c t_j+z)=52,
\]

because the added term has valuation at least $S_j>52$. This includes the
all-one completion $c=1$ and the odd-denominator rational centers used in
the report. This is a bridge between source-cylinder failure and the
approximation approach: the same low-bit error prevents the approximants
from acquiring the claimed precision.

This finite calculation uses no assumption about an infinite real limit
$α$, its algebraicity, or the behavior of an infinite nonrepeating orbit.
Those are separate hypotheses in the infinite-orbit sections.

## 5. Carry and backward suffix: locally valid ends, incompatible middle

At $n=346,s=639$, the archived carry interval is $0\le J\le78$.
The selected final nine valuations are

\[
(2,2,4,1,1,2,3,2,2),\qquad v=19.
\]

Their ternary congruence singles out $J=71$ in that interval. The associated
odd endpoint is

\[
Y=22058905633630625559373681329974072510627341517875.
\]

Backward lifting gives the positive odd suffix start

\[
Z=587574024124621928226027975264413276860833593950273.
\]

The suffix really is the actual nine-step odd trajectory from $Z$ to $Y$,
and every one of those states is at least $N$. Thus the bounded suffix test
has established something genuine. What it has not established is that our
prescribed source reaches $Z$.

The formal word reaches $Y+g$, where

\[
0.027321<g<0.027322.
\]

This is a tiny real gap relative to the 50-digit endpoint, but its reduced
denominator is $2^{587}$. Its formal offset satisfies

\[
142.135626<F_{346}^{\rm form}<142.135627,
\qquad \lfloor F_{346}^{\rm form}/2\rfloor=71.
\]

The floor agrees with the selected carry. It is not an actual integral carry
identity, since the endpoint is not an odd integer. Exact equality with the
carry lattice is essential.

After fixing the actual first 16 steps and the lifted last 9 steps, the
missing middle has length $m=321$ and total $u=569$. To join the actual
prefix endpoint $x=X_{16}$ to $Z$, its affine numerator would have to be

\[
D=2^{569}Z-3^{321}x.
\]

This is positive and lies between the source-conditioned formal extrema in
the archived receipt. Yet interval membership is not attainability. For the
chosen interpolated formal middle, with numerator $B_{\rm form}$,

\[
\frac{B_{\rm form}-D}{2^{569}}
=X_{337}^{\rm form}-Z
=\frac{2^{19}}{3^9}g
\in(0.727761,0.727762).
\]

The full-prefix numerator compared to the archived extrema is linked to the
middle numerator by the independently checked identity

\[
2^{620}Z-3^{337}z=3^{321}B_{16}+2^{51}D.
\]

The driver also reconstructs both extremal prefix words and their numerators,
so the interval comparison is tied to the same exact endpoint equation.

Moreover $v_2(B_{\rm form}-D)=1$: the first missing middle source bit
already distinguishes the interpolant from the required endpoint equation.

The exact required numerator can be examined without choosing a formal
middle. Any attainable numerator of length $m$ has the recursive form

\[
B_m=3^{m-1}+2^{a_1}B_{m-1},\qquad B_{m-1}\text{ odd}.
\]

Therefore its first letter is forced by

\[
a_1=v_2(B_m-3^{m-1}).
\]

Peeling $D$ this way first gives 2, not the interpolant's 1. Continuing
forces exactly the actual source valuations for the next 200 odd steps.
At global odd checkpoint 216 it requires $S_{216}=435>U_{216}=433$.
Consequently **no middle with these endpoints can satisfy all the prescribed
barriers**. This is an exact finite exclusion of the candidate bridge. It
does not provide a bound uniform in the residual parameter.

## 6. Source parameter cylinders give the same location

The complete 346-step word needs $s+1=640$ normalized source bits. Its
source-cylinder representative agrees with the actual $z$ in exactly 52
bits. Because $H=2^bz$ with $b=1$, the corresponding ordinary residual
parameter class agrees with the actual parameter $u=2$ in exactly 53 bits,
out of the required 641. The independent bit-by-bit inverse calculation in
the driver reproduces the archived 641-bit parameter representative.

There is no contradiction in the existence of that residue class: every
finite valuation word has other integer sources realizing it. The false
inference would be to treat its partial agreement with the particular source
$z$, or with the small parameter $u=2$, as full agreement.

## 7. What each approach decides in this example

| Approach | Actual source | Formal J71 word | Missing information if used alone |
|---|---|---|---|
| Direct odd iteration | First odd descent at 216 | First valuation error at 17 | No uniform bound for other residual parameters |
| Full shortcut replay | First descent at original time 604 | Wrong branch at residual time 52 | Same lack of a uniform bound |
| Coefficient/slack | Slack becomes negative at 216 | All 346 inequalities pass | Parity and additive correction |
| Original-target rational score | Exceeds 1 at descent | Remains below 1 | Does not enforce source admissibility |
| Chronological rational approximants | Exact precision $S_j$ at each odd checkpoint | Precision freezes at 52 after checkpoint 18 | Formal sums alone do not select the source |
| Real carry bound | Consistent with actual offsets | Floor carry 71 and tiny endpoint gap pass | Exact odd-integer lattice equality |
| Ternary suffix lift | Builds a genuine suffix from $Z$ | Selected suffix is genuinely possible | Connection from prescribed $z$ to $Z$ |
| Exact middle numerator decoding | Forces actual steps | Forced middle violates barrier at 216 | Uniform control of decoding length |
| Source/parameter cylinders | All actual source filters pass | Rejects on the next source bit after the known prefix | Efficient control over all residual parameters |

The example suggests organizing a bridge argument around three simultaneous
objects: the forward source cylinder, the real barrier, and the backward
endpoint equation. The real and rational representations are valuable for
bounding the permitted middle. Their strength is greatest when the exact
source precision is retained through every change of coordinates.

## Repository definitions used

- `research_directions/residual-parameter-cylinders/receipt.json`: the exact
  archived J71 word and its endpoint, carry, parameter, and extrema data.
- `research_directions/residual-parameter-cylinders/verify_parameter_cylinders.py`:
  residual normalization, affine numerators, complete source representatives,
  and the modular checkpoint map.
- `research_report/sections/rational_constraints.tex`: original-target
  rational coordinates and target score.
- `research_report/sections/carry_lifting.tex`: `carrylift:suffix`,
  `carrylift:backward`, and `carrylift:prefixtest`.
- `research_report/sections/chronological_approximants.tex`: `chrono:basic`,
  `chrono:completed`, and `chrono:center-errors`.

All new numerical statements in this note are regenerated by the driver.
The denominator lemma is proved above. The broader nonrepeating-orbit and
Diophantine results of the report are not inferred from this finite example.
