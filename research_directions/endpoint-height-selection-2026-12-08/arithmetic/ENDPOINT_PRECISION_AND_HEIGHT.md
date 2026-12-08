# What the actual endpoint adds to the height-selection problem

Working note, 8 December 2026. Parent publication: PR #39 at
`e4ab65c2c398290a80af00d5bc20d95e92cc721f`. No frozen file is changed.

**Result.** The actual critical endpoint extends the available precision
from the exposed cut to `P_n=U_n+8`, a linear-in-L gain. The same
arithmetic rejection constant applies. The central band also forces a
large reduced height for the direct terminal row. Accurately recentering
the endpoint does not repair that height: its rational target remains
close to the full incoming source power, and an exact endpoint center
produces a zero expression. An exact integer-translation identity shows
what interval narrowing leaves unchanged and where additional source
information must enter. No endpoint-conditioned charge bound or small-pair
existence result follows.

## 1. The full endpoint contract is essential

Retain the original source, target and shortcut clock:

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128.
\]

The odd checkpoints obey

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
y_i=\frac{3^{L+i+2}+C_i}{2^{S_i+7}},\quad
M_i=C_i-2^{S_i+7},\quad e_i=\frac{2^LC_i}{3^{L+i+2}}.
\]

The clock starts at `2z`; checkpoint `y_i` has time `1+S_i`.
Keep the certified prefix P of length `p=16` and total `S_p=51`,
and the original horizon

\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d,
\]
\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad\kappa=\log_2 3,\quad\delta_i=U_i-S_i.
\]

This note assumes an **actual** continuation through n in the full
retained feasible critical central-endpoint case. In particular all
original guards required by that case are retained, `S_n=U_n`, and
the terminal state `Y=y_n` is odd, not divisible by three, and at least N.
A guarded q-prefix alone does not supply this future information.

Write `x=y_p`, and use the unchanged band definitions

\[
\Lambda=3^m/2^{U_n-51},\quad
\Gamma=\frac{3^{L+n+2}}{2^{L+7+U_n}}\in(1,2),\quad
\Gamma_p=\frac{3^{L+p+2}}{2^{L+7+51}},
\]
\[
F=\sum_{i=p+1}^{n-1}2^{-\{(L+i+2)\kappa\}},\quad
\mathcal A=\Lambda/3+\Gamma F/3,
\]
\[
b_0=1+\Lambda,\quad c_0=62\Gamma/3,\quad
W=\mathcal A-c_0-b_0>0.
\]

The full band is

\[
\Lambda x+b_0+W/3\le Y\le\Lambda x+b_0+2W/3.       \tag{1}
\]

These definitions and the fixed rotation estimate used below are in
`research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md`,
Section 1, and
`research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md`.
The source cofactor is never reset at a later anchor.

## 2. Extra precision from the actual critical endpoint

Set `P_i=S_i+8`. Choose an original eligible anchor `a<=q-25` of
entry slack at most nine. The preceding checkpoint proves that a weight
violation in the retained range has such an anchor. Its guarded next
25 letters contain a valuation one. Let that letter occur at `a+l+1`,
where `0<=l<25`, and retain

\[
R_a=L+a+2,\quad E_a=3^{R_a},\quad K=n-a.
\]

The precision-weighted lattice theorem now uses the actual endpoints
through n, not just through q. For every

\[
P_{a+l}\le B\le P_n=U_n+8,
\]

it gives precisely the pairs `(A,D)` satisfying

\[
D+E_aA\equiv0\pmod{2^B},                             \tag{2}
\]

with a coefficient representation preserving guaranteed precision B.
The four sufficient endpoints are `a,a+l,a+l+1,n`.

The original eligibility rule is only one way to supply the valuation
one. Once such a witness is given, the same conclusion applies to any
actual anchor `p<=a<n` and a witness before n; an entry cutoff is not
a hypothesis of the lattice argument. In particular the companion
full-horizon selection may use charged terminal indices as anchors.
Its new ledger and terminal-count selection are separate results.

### Proposition 1. Terminal precision gain and arithmetic certificate

The gain over the exposed cut satisfies

\[
\boxed{P_n-P_q=U_n-U_q+\delta_q,}
\]
\[
\boxed{\lceil m/4\rceil+\delta_q
 \le P_n-P_q\le2\lceil m/4\rceil+\delta_q.}          \tag{3}
\]

In the retained source range it lies strictly between `L/2` and `4L`.
For every actual anchor `p<=a<=n`, every odd pair `(u,v)` satisfying
`v+E_a u==0 mod 2^B`, and `1<=B<=P_n`, put

\[
g=\gcd(|u|,|v|),\qquad
H=\max\{2,\operatorname{bitlength}|u/g|,
                  \operatorname{bitlength}|v/g|\}.
\]

Then the unchanged certificate is

\[
\boxed{B<\mathcal K H(r+2),\qquad
\mathcal K=1672036692832000.}                         \tag{4}
\]

**Proof.** Criticality gives `P_n=U_n+8`. Each barrier increment is
one or two, and `n-q=m-floor(3m/4)=ceil(m/4)`, proving (3). The bound
`n>17L/8-1` gives `ceil(m/4)>17L/32-17/4>L/2` for `L>=163`.
Also, using `kappa<65/41`,

\[
P_n=U_n+8
 <\frac{1297}{328}L+\frac{171}{41}<4L,                \tag{5}
\]

the last difference being `(15L-1368)/328>0`. Since `P_q>0`, this
also bounds the gain above by `4L`.

For a nonzero expression `uE_a+v`, apply the frozen signed two-logarithm
proof with the same reduced height H. It gives
`v_2(uE_a+v)<mathcal K H(r+2)`, since
`R_a<3^(r+2)` still follows from `a<=n`. If the expression is zero,
the reduced absolute pair is `(1,3^(R_a))`, so `H>R_a>=L`, whereas
`B<=P_n<4L`; (4) follows in this case too. Thus no new external
logarithmic input is needed. QED.

The certificate proof is an application of the frozen
`source-cofactor-relations-2026-12-08/arithmetic/SMALL_COMBINATION_CERTIFICATE.md`.
The original full endpoint assumption supplies the terminal precision;
neither a formal completion nor a guard only through q does so.
This extension gives more possible precision choices, but the smallest
available height can grow with B. It does not make the largest precision
optimal or supply a pair that violates (4).

## 3. The endpoint band forces a large direct terminal target

### Lemma 2. Endpoint carry lower bound

The central band implies

\[
\boxed{e_n>\frac{7159m-603159}{90000}.}               \tag{6}
\]

In particular `e_n>2` for `m>=110`, and every retained source has
`m>=330`.

**Proof.** Since `Lambda Gamma_p=Gamma`, the exact source identities
give

\[
e_n=e_p+\frac{Y-\Lambda x}{\Gamma}.
\]

The lower band endpoint, divided by Gamma, is

\[
\frac{b_0+W/3}{\Gamma}
=\frac{2}{3\Gamma}+\frac{7}{9\Gamma_p}+\frac{F-62}{9}.
\]

Use `e_p>0`, `Gamma<2`, `Gamma_p>0` and the frozen rotation bound
`F>=7159(m-1)/10000-3/5`. The result is
`e_n>1/3+(7159m-633159)/90000`, which is (6).
At m=110 its lower bound is `184331/90000>2`.
For `L>=163`, `m=floor(17L/8)-16>=330`.
As a separate elementary check, `F>(m-1)/2` alone gives
`e_n>(m-119)/18`, also sufficient for `e_n>2` in the retained range.
QED.

### Proposition 3. No direct terminal-row certificate

At an actual anchor `p<=a<=n`, put

\[
\alpha=3^{n-a},\quad Q=2^{S_n+7},\quad E_n=3^{L+n+2}
       =\alpha E_a.
\]

The direct terminal row is `(A,D)=(alpha,M_n)`, where

\[
M_n=Q(Y-1)-E_n=Q(\Gamma e_n-1).
\]

After full common-factor reduction its height satisfies

\[
\boxed{H>\kappa(L+a+2)-L>L/2.}                      \tag{7}
\]

Consequently `B/H<8` for every `B<=P_n`, far below the necessary
ratio in (4).

**Proof.** By Lemma 2, `e_n>2`, while `1/Gamma<1`. Thus M_n is
positive and, for `g=gcd(alpha,M_n)<=alpha`,

\[
\frac{M_n}{g}\ge\frac{M_n}{\alpha}
=\frac{E_a}{2^L}(e_n-1/\Gamma)
>\frac{E_a}{2^L}.
\]

Taking binary logarithms and then bit length proves the first bound.
The second uses `kappa>3/2` and `a>=16`. Combine with (5) for the
ratio bound. No restriction on the possible odd gcd was omitted.
QED.

This bound uses the actual endpoint band rather than heavy charge at
an earlier prefix. It concerns the single terminal row and its scalar
multiples, not every signed combination of endpoint rows.

## 4. Accurate endpoint recentering retains large height

### Lemma 4. The central band has a close odd center

Let `Y_c` be an odd integer nearest the midpoint of the real interval
in (1). Then

\[
\boxed{|Y-Y_c|<m/9+1<L/4.}                         \tag{8}
\]

**Proof.** Its width is `W/3`. Since
`W=Gamma F/3-62Gamma/3-1-2Lambda/3<Gamma F/3`
and `F<m-1`, the width is less than `2m/9`.
Every real number is within one of an odd integer, so
`|Y-Y_c|<=W/6+1<m/9+1`. Finally
`m<=17L/8-16` gives
`m/9+1<=17L/72-7/9<L/4`. QED.

### Proposition 5. The exactly recentered terminal row

Put `delta=Y-Y_c`, an even integer, and retain the exact source pair

\[
A=\alpha,\qquad
D=M_n-Q(Y_c-1)=Q\delta-E_n.                         \tag{9}
\]

This pair preserves every source congruence of precision `B<=P_n`.
If `delta!=0`, its reduced height obeys

\[
\boxed{H>P_n.}                                                \tag{10}
\]

If `delta=0`, it gives the exact-zero expression `AE_a+D=0`, with
reduced pair `(1,-E_a)` and height greater than `R_a>=L`.

**Proof.** Since Y_c is odd, `Q(Y_c-1)` is divisible by
`2Q=2^(P_n)`. Also `AE_a+D=Q delta` has this divisibility.
The full common divisor is exactly

\[
g=\gcd(\alpha,D)=\gcd(3^{n-a},\delta),             \tag{11}
\]

because Q is a power of two. For nonzero delta, `g<=|delta|<L/4`.
Moreover `E_n/Q=Gamma 2^L>2^L`, so

\[
\frac{|D|}{g}
\ge\frac{E_n-Q|\delta|}{|\delta|}
>Q\left(\frac{4\,2^L}{L}-1\right)>2Q=2^{P_n}.
\]

The last strict inequality follows from `2^L>=L+1>3L/4`.
Thus its bit length is greater than P_n. If delta is zero,
`D=-alpha E_a` and the full gcd is alpha, proving the remaining
statement. QED.

### Proposition 6. Rational recentering does not evade the height

Let t and J be odd integers with

\[
\left|Y-\frac Jt\right|<L/4.
\]

Define the integer pair

\[
A=t\alpha,\qquad
D=tM_n-Q(J-t)=Q(tY-J)-tE_n.                         \tag{12}
\]

It preserves precision P_n, and after any common-factor reduction

\[
\boxed{H>\kappa(L+a+2)-1>L.}                       \tag{13}
\]

**Proof.** The numbers tY-J and J-t are even, so (12) preserves
all precisions up to P_n. Its ratio is exactly

\[
\frac DA=-E_a\left(1-
 \frac{Y-J/t}{\Gamma2^L}\right).
\]

The distance bound makes the parenthesis positive and greater than
one half. For the reduced nonzero integer first coordinate A',
`|D'|=|A'||D/A|>=|D/A|>E_a/2`. Its bit length is therefore greater
than `kappa R_a-1`, and this exceeds L for `a>=16,L>=163`.
This also covers an exact center, whose linear-form expression is zero.
QED.

These are precise failures of terminal-row recentering. They do not
exclude other signed combinations or a use of the endpoint contract
that restricts which source parameters and residues can occur.

## 5. Exact endpoint-lift invariance, including odd reduction

Fix the actual source exponent, anchor and terminal precision, and
consider the terminal-row/vertical span at `B<=P_n`:

\[
\mathcal T_B(Y)=\operatorname{span}_{\mathbb Z}
\{(\alpha,M_n),(0,2^B)\}.
\]

For the admissible range of Section 2, the vertical generator is
supplied by the valuation-one rows with their required dyadic weights.
The algebraic identity below does not by itself supply that generator
outside the stated range.

### Proposition 7. The endpoint label changes only an integer lift

For every odd endpoint label Y,

\[
\boxed{\mathcal T_B(Y)=
 \{(\alpha t,\,2^Bz-\alpha tE_a):t,z\in\mathbb Z\}.}          \tag{14}
\]

Thus this span is independent of the endpoint label, even if its real
interval is narrowed to a singleton. Its odd saturation is the full
congruence lattice

\[
\{(u,v):v+E_a u\equiv0\pmod{2^B}\}.
\]

**Proof.** Write `h=(Y-1)/2`. Then
`M_n=2^(P_n)h-alpha E_a`. In a row combination, replace z by
`z+2^(P_n-B)th`. This is an integer translation and proves (14).
For any pair `(u,v)` in the displayed congruence lattice,
`alpha(u,v)` belongs to (14). Since alpha is odd, division by alpha
preserves the same dyadic congruence. Conversely any odd division of
a pair in (14) stays in that congruence lattice. QED.

In particular, every primitive odd pair in the full lattice is the
full odd-gcd reduction of an integer combination using only the
terminal row and the vertical generator. Indeed,

\[
\alpha(u,v)=u(\alpha,M_n)+(0,2^Bz),\qquad
z=\frac{\alpha v-uM_n}{2^B}\in\mathbb Z,
\]

and the pair on the left has gcd alpha. Substituting the explicit
valuation-one formula for the vertical vector uses only endpoints
`a+l,a+l+1,n`. This is a three-endpoint representation **after odd
reduction**, not an assertion that those three weighted rows themselves
generate the full unreduced integer lattice. No coefficient-size bound
or small-pair existence statement follows.

No realizability is asserted for every label in an endpoint interval.
For a fixed actual source its actual endpoint is unique. Identity (14)
states precisely that the terminal-state label enters this pair
construction as an integer lift. The true endpoint condition may
restrict which parameters or prefixes are possible; that restriction
has not been discarded or proved ineffective.

## 6. Quantified missing information

For a fixed actual anchor, B and a candidate odd multiplier u, the
existence of a small residual is exactly the alignment condition

\[
\operatorname{dist}(uE_a,2^B\mathbb Z)<2^h,
\qquad 0<|u|<2^h,
\qquad h=\left\lfloor\frac{B}{\mathcal K(r+2)}\right\rfloor\ge2,
\]

with odd primitive coordinates after reduction. Formula (14) shows
why a bound on the width of the endpoint interval alone is not yet
this alignment: it changes an integer lift and does not estimate the
fractional part of `uE_a/2^B`. For example,

\[
\frac{M_n}{2^B}
=2^{P_n-B}\frac{Y-1}{2}-\frac{E_n}{2^B}
\]

has a first term that is exactly an integer for every odd Y.

A successful endpoint argument must derive the alignment condition
from the **membership of the actual source** in the endpoint case,
from the structured word/cofactor data with `C_0=13`, or from some
additional arithmetic relation. It cannot count dependent endpoint
congruences as independent trials. Nor can it substitute an unrelated
source residue, ordinary odd start, or variable initial cofactor.
The results above identify usable extra precision and limitations of
specific natural height constructions; they do not prove the missing
endpoint-conditioned weight bound or universal convergence.

## 7. Verification scope

The exact controls use the genuine base source only. They reconstruct
its certified incoming prefix from the original cofactor 13, then
evaluate the critical band as an interval of candidate labels at the
prescribed n and total U_n. Those labels are **not** asserted to be
actual endpoints or to have a representing full valuation word.
Separate actual-prefix controls through index 212 test the source
identities without changing the initial cofactor. Large-L floor and
constant checks use symbolic integers and rational inequalities only;
no full nonbase source is materialized. The ordinary proofs establish
the uniform claims, not the finite controls.
