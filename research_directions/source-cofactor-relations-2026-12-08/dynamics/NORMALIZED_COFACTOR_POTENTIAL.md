# Normalized late-word cofactors: exact drift and a height dichotomy

Date: 8 December 2026. This is a new research audit after the cutoff-nine
ledger. No prescribed-source occupation upper bound is established here.

The direct late-word cofactor has a simple exact normalization. That
normalization exposes a signed drift, but the drift is not forced to
have one sign by complete-word actualness. For nonneutral short words,
the normalized ratio still has ordinary logarithmic height proportional
to the elapsed valuation total. The exact low-height exception consists
of words whose valuations are all two; those words can carry positive
renewal charge while leaving the normalized potential unchanged.

These conclusions address a specific proposed potential and its ordinary
height. They do not rule out a source-dependent potential using additional
information from the fixed initial cofactor, parameter, or full endpoint.

## 1. Contract and notation

Retain the prescribed source and original target

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,
\quad z=(3^{L+2}+13)/128.
\]

The odd trajectory starts at `y_0=z`, has positive valuations
`2^(a_(i+1))*y_(i+1)=3y_i+1`, and `S_i=sum_(h=1)^i a_h`.
The shortcut clock begins at `2z`; checkpoint `y_i` is at time
`1+S_i`. The certified prefix is

\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad S_p=51.
\]

Keep `n=floor(17L/8)`, `m=n-p`, `d=floor(3m/4)`, `q=p+d`,
and the original barriers and coefficients

\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\delta_i=U_i-S_i,\quad\kappa=\log_2 3,
\quad\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}}=2^{\delta_i}/f_i.
\]

Actual guards through the relevant cut are interpreted in the retained
range `r>=4, n<=3L-2`. No guard at `q+1` is inferred. No future
critical total or central endpoint follows from the identities below;
any strict-loss contradiction must retain all of those additional
hypotheses from the cutoff component.

The original cofactor and normalized carry are

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
e_i=\frac{2^LC_i}{3^{L+i+2}},\quad
y_i=\Gamma_i(2^L+e_i),\quad
e_{i+1}-e_i=\frac1{3\Gamma_i}.
\tag{1}
\]

All C_i are positive odd integers. Define a **shifted cofactor** and
its normalized value by

\[
M_i=C_i-2^{S_i+7},\qquad
X_i=\frac{2^L M_i}{3^{L+i+2}}=e_i-\frac1{\Gamma_i}.
\tag{2}
\]

The M_i are odd and may have either sign at low carry. If a checkpoint
is guarded and `e_i>=2^16`, then `M_i>0` and `X_i>0`. Logarithms
of M or X below are used only in that positive range.

For a positive word G from a to b=a+k, write its total V and ordered
numerator as

\[
V=\sum_{h=1}^k a_{a+h},\quad
B_G=\sum_{h=0}^{k-1}3^{k-1-h}2^{S_{a+h}-S_a},\quad
T_G=3^k+B_G-2^V.
\tag{3}
\]

A completed original charged block at entry cutoff nine has `k<=4`,
internal total at most nine, and guarded crossing valuation at most
seven; hence `V<=16`. Its terminal slack is in 0,...,5 and its
positive terminal weight is one of
`(100304,79648,58048,44592,20652,12821)`.

## 2. The late-word target is a terminal shifted cofactor

### Proposition 1. Exact shifted recurrence and normalization

For any complete positive word G,

\[
\begin{aligned}
C_b&=3^kC_a+2^{S_a+7}B_G,\\
M_b&=3^kM_a+2^{S_a+7}T_G,\\
X_b-X_a&=\frac{T_G}{3^k\Gamma_a}.
\end{aligned}
\tag{4}
\]

In particular the proposed late-word target
`3^k*C_a+2^(S_a+7)*(B_G-2^V)` is exactly M_b. On a single step,

\[
X_{i+1}-X_i=\frac{4-2^{a_{i+1}}}{3\Gamma_i}.
\tag{5}
\]

**Proof.** Iterating (1) proves the first identity. Subtract
`2^(S_b+7)=2^(S_a+7)*2^V`, and use
`C_a=M_a+2^(S_a+7)`, to obtain the second. Divide by
`3^(L+b+2)/2^L` for the third. The length-one numerator is
`T_(a)=4-2^a`. QED.

Thus valuation one gives positive drift, valuation two gives zero
drift, and every valuation at least three gives negative drift. This
is an exact statement using the entire incoming carry, not a reset at a.

At the three consecutive completed charged blocks of the actual base
source, the inherited words are

| Actual block | Word G | T_G | Drift of X |
|---|---|---:|---|
| 207 to 209 | (2,3) | -16 | negative |
| 209 to 212 | (1,1,1) | 38 | positive |
| 212 to 214 | (4,2) | -36 | negative |

These are actual prescribed-source blocks with their original guards
and zero inverse refinements. They disprove an unconditional one-sign
drift assertion for X on actual charged blocks. Their carry is below
`2^16`, and some X values are negative, so they are **not** claimed
as counterexamples to a logarithmic theorem restricted to high carry.

## 3. Exact dyadic precision and the neutral exception

### Proposition 2. The first departure from valuation two

If G consists only of twos, then `T_G=0`. Otherwise let h be the
number of its initial twos and let A be the first valuation different
from two. Then

\[
\boxed{v_2(T_G)=
\begin{cases}
2h+1,&A=1,\\
2h+2,&A\ge3.
\end{cases}}
\tag{6}
\]

Consequently `T_G=0` if and only if G is all twos. For a complete
charged word at cutoff nine, every nonzero T_G has valuation at most
eight.

**Proof.** The length-one recurrence in (4) telescopes to

\[
T_G=\sum_{j=0}^{k-1}3^{k-1-j}2^{S_{a+j}-S_a}
       (4-2^{a_{a+j+1}}).
\tag{7}
\]

The first h terms are zero. The next term has valuation `2h+1`
when A=1 and `2h+2` when A>=3. In the former case every later
term has valuation at least `2h+2`; in the latter every later term
has valuation at least `2h+4`. Thus the first nonzero term has unique
least valuation and cannot cancel. If every term is zero, every
valuation is two. Finally `h<=k-1` and `k<=4` give the bound eight.
QED.

### Corollary 2.1. Actualness determines the corresponding incoming bits

For a complete actual word G that is not all twos,

\[
v_2(y_a-1)=v_2(T_G).
\tag{8}
\]

For an all-two actual word of length k with `y_a>1`,

\[
v_2(y_b-1)=v_2(y_a-1)-2k,
\qquad v_2(y_a-1)\ge2k+1.
\tag{9}
\]

**Proof.** The exact affine word identity gives

\[
2^V(y_b-1)=3^k(y_a-1)+T_G.
\tag{10}
\]

The left side is divisible by `2^(V+1)` because y_b is odd.
The value in (6) is at most V: if the first different valuation is
one, its preceding total plus that valuation is `2h+1`; if it is at
least three, the preceding total plus that valuation exceeds `2h+2`.
Two summands on the right can have sum divisible by `2^(V+1)` only
if their valuations agree. This proves (8). For an all-two word,
`V=2k` and `T_G=0`; (10) gives (9). QED.

Terminal oddness is essential here, including when `v_2(T_G)=V`.
This is a local restriction on the actual incoming checkpoint. It
does not bound how often those incoming residues occur in the evolving
prescribed source.

### Proposition 3. Consecutive neutral steps have bounded residence

If an all-two run of k valuations begins at slack at most nine and
is guarded through its last checkpoint within the retained cut, then
`k<=24`. If it begins just after a completed charged block, so its
entry slack is at most six, then `k<=16`.

**Proof.** Write `theta_i={(L+i+2)*kappa}`. Along the run,

\[
0\le\delta_{a+k}
=\delta_a-(2-\kappa)k+\theta_a-\theta_{a+k}.
\]

Since `theta_a<1` and `theta_(a+k)>=0`,
`(2-kappa)k<delta_a+1`. The exact power comparison
`3^41<2^65` gives `2-kappa>17/41`. Thus
`k<410/17` or `k<287/17`, respectively. At a guarded crossing of
a charged block, the next slack is
`sigma+(U_b-U_(b-1))-a_b<=5+2-1=6`, giving the second case.
QED.

Both integer bounds are attained by free-phase formal all-two runs:
take phase power `1/f=127/64`, initial slack nine or six, and length
24 or 16. The next valuation two loses the guard. These examples are
not claimed to be prescribed-source trajectories. A bound on one
neutral run does not bound the number of runs or the total charge.

## 4. Reduced height remains large outside the neutral case

### Theorem 4. Exact precision and reduced denominator

Let G be a completed original charged block with entry slack at most
nine and a guarded crossing. Suppose `e_a>=2^16`. If G is not all
twos, then

\[
v_2\left(\frac{X_b}{X_a}-1\right)
=S_a+7+v_2(T_G),
\tag{11}
\]

and the reduced positive denominator D of its normalized ratio is

\[
\boxed{D=
\frac{3^kM_a}{\gcd(3^kM_a,T_G)}
>\frac{3^kM_a}{2^{16}}
>3^k2^{S_a+6}.}
\tag{12}
\]

In particular the ordinary logarithmic height of `X_b/X_a` is
greater than `(S_a+6)*ln2+k*ln3`. For an all-two word,
`X_b/X_a=1` and its height is zero.

**Proof.** The guard implies `Gamma_a>=1`, so

\[
M_a=2^{S_a+7}(\Gamma_a e_a-1)
\ge2^{S_a+7}(2^{16}-1)>2^{S_a+22}>0.
\tag{13}
\]

The guarded terminal likewise has positive M_b. Equation (4) gives

\[
\frac{X_b}{X_a}=
\frac{M_b}{3^kM_a}
=1+\frac{2^{S_a+7}T_G}{3^kM_a}.
\]

The denominator before reduction is odd, which proves (11). Since
`3^kM_a` is odd,

\[
\gcd(3^kM_a,M_b)=\gcd(3^kM_a,T_G).
\tag{14}
\]

Every internal partial total is at most nine, so
`B_G<=512*(1+3+9+27)=20480`; also `3^k<=81` and `2^V<=65536`.
Thus

\[
-65536<T_G<20561<65536.
\]

For nonzero T_G the gcd in (14) is at most `|T_G|<2^16`,
proving (12) by (13). The height of a reduced positive rational is
at least the logarithm of its reduced denominator. When `T_G=0`,
the ratio is exactly one. QED.

This result concerns the ordinary height of this particular normalized
rational. It does not rule out nonlinear or source-dependent
arguments exploiting more than that height. The neutral case is kept
separate; applying (12) to an all-two word would be false.

## 5. Why normalized logarithmic height does not yet pay for charges

On the positive range the natural potential is exactly

\[
\Phi_i=\ln M_i-(L+i+2)\ln3+L\ln2=\ln X_i.
\tag{15}
\]

Since `X_i=e_i-1/Gamma_i`, at a guarded checkpoint with `e_i>=E>1`,

\[
\ln(e_i-1)\le\Phi_i\le\ln e_i,
\quad
0\le\ln e_i-\Phi_i\le-\ln(1-1/E).
\tag{16}
\]

Thus this normalization is the logarithm of the existing carry, up
to a uniformly small correction in the heavy range.

### Proposition 5. A uniform small-increment bound

For a completed original static-barrier block with both endpoints
guarded and `e_a>1`,

\[
|X_b-X_a|<\frac43,\qquad
|\Phi_b-\Phi_a|<\frac4{3(e_a-1)}.
\tag{17}
\]

**Proof.** The inherited original block budget gives
`0<e_b-e_a<1/3`. Both reciprocal endpoint coefficients lie in
`(0,1]`, so (2) gives `-1<X_b-X_a<4/3`. Also both X endpoints
are at least `e_a-1>0`. Integrate `1/t` between them, or apply the
mean-value theorem for the logarithm, to obtain (17). QED.

This is an upper bound on potential change, not an upper bound on
charge. A source theorem would still be needed to force a useful
signed payment or to charge the many small increments differently.

### Explicit high-carry controls outside the prescribed contract at fixed L

The following examples deliberately change the initial cofactor. They
do **not** refute a theorem that uses `C_0=13` and the exact source.
They test whether a proposed local inequality actually uses that source
information, rather than only positivity, the original phase, guards,
and the terminal-odd word congruence.

For any fixed complete actual word through b with total S_b, replace
the initial odd value by

\[
z_t=z+2^{S_b+1}t,\quad t\ge1,
\qquad C_{0,t}=13+2^{S_b+8}t.
\tag{18}
\]

The entire word remains actual, including terminal oddness. Keeping L,
N, the totals and original coefficients fixed gives

\[
e_{i,t}=e_i+\eta_t,\quad X_{i,t}=X_i+\eta_t,
\qquad
\eta_t=\frac{2^{L+S_b+8}t}{3^{L+2}}.
\tag{19}
\]

Indeed its checkpoint difference is
`3^i*2^(S_b+1-S_i)*t`, an even positive integer at every `i<=b`.
The original guards are preserved. Formula (19) follows directly by
propagating the changed initial cofactor. The drift of X across a
fixed charged block stays exactly the same, while the incoming carry
can grow arbitrarily large. In particular the two opposite-sign actual
base words in Section 2 give high-carry controls with both signs of
`Phi_b-Phi_a`. Their starting values are ordinary positive integers,
but they are not the prescribed `z` for their fixed `L=163`.
Some members of the infinite translated family may numerically equal
prescribed starting values for different parameters and different L.
The control keeps `L=163`, its original target and coefficients, so it
does not assert that the numerical family is disjoint from all sources.

There is also an exact neutral positive-charge control. Keep the actual
base word through index 207 and append `(2,2,2)`. Its entry slack is
four; it is a completed charged block with internal length two,
undershoot zero, terminal slack three, and weight 44592. If W denotes
the entire resulting word, of total 421 and length 210, its complete
word residue is

\[
R(W)=(2^{421}-B_W)3^{-210}\pmod{2^{422}}.
\]

Choose the initial odd value `z'=R(W)+2^422` and
`C'_0=128*z'-3^165`. The full word is actual and positive, C'_0 is
positive odd, the original coefficients and target are retained, and
the checker verifies the original guards and `e_207>2^16`.
Nevertheless `T_(2,2,2)=0`, so X and Phi are exactly constant across
this positively charged block. Here `C'_0!=13`, explicitly identifying
the missing prescribed-source hypothesis. None of these alternative
initial values is asserted to satisfy the full future q/n endpoint case.

Therefore no inequality charging every completed block's positive
weight to a fixed multiple of either signed or absolute change of
this Phi can follow from those local conditions alone. For nonneutral
blocks, (19) and (17) also make the absolute logarithmic change tend
to zero while the charge remains fixed. This is a limitation of a
specific source-blind potential argument, not of every possible
source-dependent potential.

## 6. Conclusion and exact verification scope

The useful proved results are the exact shifted recurrence, the
first-departure valuation formula, bounded residence of one neutral
run, and the reduced-height dichotomy. The actual guarded base blocks
show that zero refinements need not give one sign of normalized drift.
The high-carry controls identify precisely why the fixed initial
cofactor must enter a stronger argument.

The companion `verify_normalized_cofactor.py` checks these identities
with exact integers and fractions, all 910 complete cutoff-nine envelope
words, reduced gcds, actual base blocks, and the explicitly different
initial values in Section 5. Its `validation.json` binds the source
files and records each scope separately. No full nonbase prescribed
source, historical suite, Lean replay, external theorem, or external
peer review is claimed. The ordinary proofs above are the uniform
arguments; finite controls test formulas and boundaries.

No upper bound on `W_(<=9)` for the prescribed source was obtained.
In particular this audit does not prove `W_(<=9)<=2100m`, any new
first-overweight bit forcing, or a Collatz contradiction. The full
source and endpoint-dependent upper-bound task remains open.
