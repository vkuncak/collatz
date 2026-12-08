# Exact central-band carry and the height of alternative endpoint cofactors

Date: 8 December 2026. Research parent: PR #39,
`e4ab65c2c398290a80af00d5bc20d95e92cc721f`.

**Status.** The inherited central interval gives an exact normalized-carry
corridor. A further elementary consequence is that any two distinct odd
endpoint candidates in that interval have a large reduced cofactor ratio,
even though its real value is between one half and two. This is a proved
height restriction on **alternative candidate labels**. It does not make
two candidates into simultaneous actual endpoint relations, establish
their attainability, or bound the original charged weight.

The terminal precision extension, terminal-row lattice invariance,
single-row height and rational recentering are treated separately in the
arithmetic part of this checkpoint. They are not reproved here.

## 1. Preserve the full source and the inherited central interval

Retain

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128.
\]

The shortcut clock starts at `2z`; the odd checkpoint `y_i` is at time
`1+S_i`. The certified actual prefix has length `p=16`, total `S_p=51`
and endpoint `x=y_p`. The full incoming source cofactor is retained:

\[
C_0=13,\qquad C_{i+1}=3C_i+2^{S_i+7},\qquad
e_i=\frac{2^LC_i}{3^{L+i+2}},\qquad
y_i=\Gamma_i(2^L+e_i),
\]
\[
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}},\qquad
U_i=\lfloor(L+i+2)\log_2 3\rfloor-L-7.
\]

Put `n=floor(17L/8)`, `m=n-p`, `s=U_n`, and

\[
\Gamma=\frac{3^{L+n+2}}{2^{L+7+s}}\in(1,2),\qquad
\Lambda=\frac{3^m}{2^{s-51}}=\frac\Gamma{\Gamma_p},
\qquad H=\sum_{i=p+1}^{n-1}2^{-\{(L+i+2)\log_2 3\}}.
\]

The certified prefix has `Gamma_p>24` and `e_p>0`. The definitions and
central-band scope are inherited from
`research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md`,
Section 1. In its notation define

\[
A=\frac\Lambda3+\frac\Gamma3H,\quad
a_0=1+\Lambda,\quad c=\frac{62\Gamma}3,\quad
W_{\rm band}=A-c-a_0>0,\quad w=\frac{W_{\rm band}}3.
\]

An endpoint **candidate** here is an odd integer `Y`, not divisible by
three, in the unchanged interval

\[
\Lambda x+a_0+w\le Y\le\Lambda x+a_0+2w.       \tag{1}
\]

Every such candidate is greater than the original `N`, since
`Lambda x=Gamma(2^L+e_p)>2^L`. No suffix has been fixed. To apply a
statement to the actual `e_n`, require that the actual continuation from
the prescribed source satisfies the complete retained feasible endpoint
contract, including `S_n=s` and (1). Prefix guards alone do not assert
that continuation. The band width `W_band` is not the charged weight
`mathcal W_(<=9)`.

## 2. Exact carry corridor

### Proposition 1

For any candidate `Y`, define its required normalized carry
`epsilon(Y)=Y/Gamma-2^L`. Then (1) is equivalent to

\[
\boxed{
e_p+\frac{H-62}{9}+\frac{2}{3\Gamma}
                  +\frac{7}{9\Gamma_p}
\ \le\ \varepsilon(Y)\ \le\
e_p+\frac{2(H-62)}9+\frac{1}{3\Gamma}
                  +\frac{5}{9\Gamma_p}.}           \tag{2}
\]

If `Y=y_n` is actual with critical total, then `epsilon(Y)=e_n`.
Every candidate, and hence every such actual endpoint, satisfies the
following bound on carry added after the certified prefix:

\[
\boxed{\varepsilon(Y)-e_p>
       \frac{7159m-603159}{90000}.}                  \tag{3}
\]

**Proof.** The exact identity `Lambda x=Gamma(2^L+e_p)` and

\[
\frac w\Gamma
 =\frac{H-62}{9}-\frac1{3\Gamma}-\frac2{9\Gamma_p}
\]

turn the two ends of (1) into (2). The inherited rotation calibration,
Section 3 of `AGGREGATE_LOSS_CALIBRATION.md`, gives

\[
H\ge\frac{7159}{10000}(m-1)-\frac35.
\]

Subtract `e_p` from the lower end of (2), and use this estimate together
with `Gamma<2` and `Gamma_p>0`. It gives the strict lower bound

\[
\varepsilon(Y)-e_p>
\frac1{9}\left(\frac{7159}{10000}(m-1)-\frac35-62\right)
+\frac13=\frac{7159m-603159}{90000}.
\]

No new rotation estimate or hypothesis about the final block is used.
QED.

## 3. Alternative endpoint candidates give large reduced ratios

Set

\[
Q=2^{s+7},\qquad E=3^{L+n+2},\qquad P_n=s+8,
\qquad \eta=\Gamma e_p+\Lambda>0.
\]

For each candidate define its required shifted terminal cofactor

\[
M(Y)=Q(Y-1)-E.
\]

When the candidate is the actual terminal endpoint this is the full
source quantity `C_n-Q`. Otherwise it is only the cofactor that such
an endpoint would require.

### Theorem 2

Every candidate has a positive odd integer `M(Y)`, with

\[
\boxed{Q(\eta+w)\le M(Y)\le Q(\eta+2w).}            \tag{4}
\]

For distinct odd candidates `Y,Y'` in (1), put
`Delta=|Y'-Y|` and `g=gcd(M(Y),M(Y'))`. Then

\[
g=\gcd(M(Y),\Delta),\qquad
g\le\frac\Delta2\le\frac w2,                       \tag{5}
\]
\[
\boxed{\frac{M(Y)}g,\ \frac{M(Y')}g
       >\frac{2Qw}{\Delta}\ge2Q=2^{P_n}.}            \tag{6}
\]

Consequently both reduced coordinates of the ratio `M(Y')/M(Y)`
have bit length at least `P_n+1=s+9`; its logarithmic rational height
is greater than `P_n log(2)`. If ordered so the ratio is at least one,
it is nevertheless strictly less than two.

**Proof.** Substituting (1) and
`E/Q=Gamma*2^L` into `M(Y)/Q=Y-1-E/Q` gives (4).
Since `Q` is even and `E` is odd, `M(Y)` is odd; (4) makes it
positive. Also `M(Y)>Qw` because `eta>0`.

The difference of the two cofactors is `Q(Y'-Y)`. Their common divisor
is odd and therefore coprime to `Q`, giving the equality in (5).
The difference of two odd candidates is even, so its positive odd
divisor `g` is at most `Delta/2`. Both candidates lie in an interval
of width `w`, proving the remaining inequality in (5). Dividing
`M(Y)>Qw` and `M(Y')>Qw` by `g` proves (6). Finally (4) gives

\[
\frac{\max(M(Y),M(Y'))}{\min(M(Y),M(Y'))}
\le\frac{\eta+2w}{\eta+w}<2.
\]

The height statements follow from the reduced positive integer
coordinates. QED.

If a further necessary filter restricts the candidates to a subinterval
of (1) of width `v>0`, every pair in that smaller interval satisfies
the stronger bound

\[
\frac{M(Y)}g,\ \frac{M(Y')}g>\frac{2Qw}{v}.           \tag{7}
\]

Thus narrower candidate intervals strengthen this particular lower
height bound. They do not turn real closeness into a low-height ratio.
If there are zero or one candidates, there is no candidate pair and
Theorem 2 makes no assertion of a ratio.

The candidate set is small relative to the numerical endpoint: it has
at most `2 floor(w/6)+2` elements, because it uses only the two residue
classes `1,5 mod 6`. Since

\[
w<\Gamma H/9<2(m-1)/9,
\]

this count is less than `2(m-1)/27+2`, in particular `O(L)`.
This count does not measure actual realizability. The ratio in
Theorem 2 combines two alternative labels; neither the theorem nor
this count authorizes using both as actual endpoint rows in one
source relation. General linear combinations of genuine orbit rows
are not covered by the ratio lower bound.

## 4. Exact controls and the next source-dependent step

`verify_central_band.py` reconstructs the actual length-16 prefix at
`j=0`, `r=4`, `L=163`, directly from the prescribed source and `C_0=13`.
It then constructs the inherited critical band by rational arithmetic.
At `n=346`, `m=330`, `s=639`, the width `w` is strictly between 36
and 37. There are 12 allowed candidate labels, at offsets

`0, 2, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32`

from the first. All 66 pairs satisfy (5)--(7); the minimum reduced
coordinate bit length is 648, exactly the integer lower bound `s+9`.
These are candidate controls, not 12 actual terminal states. The checker
does not assert that the base trajectory reaches a feasible critical
central endpoint. A separate generic negative control shows that two
nearby positive odd cofactor targets need not satisfy (6) when the
central placement (4) is omitted; it is not prescribed-source data.

A positive continuation must retain an actual ordered word together
with the source. For a proposed remaining word `G` of length `m`,
total `u=s-51` and ordered numerator

\[
B(G)=\sum_{i=0}^{m-1}3^{m-1-i}2^{a_1+\cdots+a_i},
\]

the exact compatibility condition for one selected endpoint is

\[
\boxed{3^m x+B(G)=2^uY.}                             \tag{8}
\]

The original barriers and charged-block positions must belong to this
same word. Equation (8) with odd `Y` is the complete terminal-odd source
condition; it may not be replaced by independent interval membership
and suffix residues. Its exact decoder and its replay limitation are
already proved in
`research_directions/residual-prefix-suffix/PREFIX_SUFFIX_BRIDGES.md`,
Sections 2 and 5. The same note's Section 6 proves that logarithmic-depth
backward interval/residue pruning alone leaves a linear-size bulk.

The concrete next route is therefore to couple a **long exact backward
word** for a selected `Y` with the prescribed source inverse along
charged windows. The source inverse keeps the full prefix and its
terminal oddness bit; at a shallow anchor its canonical residue is the
ordinary parameter `j`, with the high bits zero. A useful new theorem
would show that every heavy word compatible with one of these endpoints
forces a nonzero inverse bit above `bitlength(j)`, or give a direct
upper bound on the zero refinements along that same word. The short
inverse formula is available in
`research_directions/entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md`,
Section 1. Such a coupling is not supplied by (2)--(8), by the small
number of endpoint labels, or by treating the backward branches as
independent. No charge-to-inverse exclusion is claimed here.
