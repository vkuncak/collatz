# Deep-entry carry and a bounded-anchor source obligation

Date: 8 December 2026. This reconstructs the complete ordinary derivation
preserved during the workspace outage. It is a fresh recovery, not a
byte-identical restoration of the lost files or their receipt.
The terminal-depth input is published at
`a0651647de500d94d3e80614b4aecd3d93949fcf`.
The immediately preceding changing-slack component, frozen at
`29954f07112df5041d64955940ec773968b32b8e`, supplies the
disjoint-variation bound and its exact source-word interpretation.

## Results and mathematical status

Expensive renewals entering from high slack spend a bounded amount of
downward slack variation. Their old fixed weights satisfy

\[
\mathcal W_{>D}\le\frac{79648}{D}(U_q-S_p-d)
\qquad(D\ge5).
\tag{1}
\]

At the growing cutoff D=r this is less than `2^(-38)m` on every
nonbase prescribed parameter. A better estimate retains the small
incoming carry term instead of charging every deep block its full old
terminal weight. For D>=7, its excess price per unit of downward
variation is at most

\[
\rho_D=\frac1D\left(\frac{869}{9720}+\frac1{3\,2^{D+1}}\right).
\tag{2}
\]

At the **fixed** cutoff D=7, a weighted source budget
`W_(<=7)<=512m`, or the sufficient count `196 B_(<=7)<=m`, would
contradict every retained nonbase feasible strict-loss failure. The
remaining blocks have at most 64 internal words, and at most 448
complete words when the following anchor is guarded.

**Neither this source budget nor the source count is proved.** A finite
local vocabulary is not an upper bound on long concatenations. The
source-precision lemma below generalizes an already published shallow
inverse-residue lemma: even these bounded-anchor events determine source
precision proportional to L. The zero high inverse bits remain an
unproved bridge to a count, not a newly solved source constraint.

## 1. Retained contract and charged blocks

Retain the exact family and original target

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128.
\]

The odd checkpoints start at y_0=z, with
`2^(a_(i+1))*y_(i+1)=3*y_i+1`. The prefix is

\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad S_p=51.
\]

The shortcut clock begins at 2z; y_i occurs at time `1+S_i`.
Set

\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad d=\lfloor3m/4\rfloor,
\quad q=p+d,
\]
\[
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad w_i=U_i-U_{i-1},\quad\delta_i=U_i-S_i,
\]
\[
f_i=2^{-\{(L+i+2)\kappa\}},\quad
\Gamma_i=2^{\delta_i}/f_i,\quad
e_{i+1}-e_i=1/(3\Gamma_i),\quad
\Delta e=e_{q+1}-e_{p+1}.
\]

All upper estimates use the original coefficients and incoming carry.
Assume actual guards through q, in the retained equivalence range
`r>=4, n<=3L-2`. The algebraic block estimates also hold for positive
formal profiles with these coefficients. A guarded prefix through q
does not assert its future critical total or central endpoint. All
retained actual feasibility and endpoint hypotheses are still required
when the strict-loss comparison is used.

Partition the original visits p,...,q into static-barrier blocks

\[
b=\min(\min\{i>a:S_i>U_a\},q+1),\quad c=b-1,\quad
\ell=c-a,\quad t=\ell+1,
\]
\[
x=\delta_a,\quad u=U_a-S_c\ge0,\quad
h=U_c-U_a,\quad\sigma=\delta_c=h+u.
\tag{3}
\]

The block cost is `A_B=e_b-e_a`; it requires no valuation or guard at
b, including when the last block is truncated. Write

\[
\lambda=\frac{211}{19440}=\frac{3376}{311040},\quad
\mathcal E=\{\ell\le3,\ u+\ell\le4\},
\]
\[
\mathcal C=\{B\in\mathcal E:0\le\sigma\le5\},\quad
(w_0,\ldots,w_5)=(100304,79648,58048,44592,20652,12821).
\]

Here w_sigma denotes a terminal **weight**; the indexed w_i above
denotes a barrier increment. For clarity all sums of weights use an
explicit terminal subscript sigma. Define

\[
\mathcal W_{\le D}=\sum_{B\in\mathcal C,\ x\le D}w_\sigma,
\quad\mathcal W_{>D}=\sum_{B\in\mathcal C,\ x\ge D+1}w_\sigma,
\quad B_{\le D}=|\{B\in\mathcal C:x\le D\}|.
\tag{4}
\]

These count the **original** charged blocks, restricted by their
**anchor** slack. They do not count all shallow visits or a different
partition. The published
[terminal-depth ledger](../../renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md)
gives

\[
\Delta e\le\lambda(d+1)
 +\frac{\mathcal W_{\le D}+\mathcal W_{>D}}{311040}
 -\frac1{3\Gamma_p}.
\tag{5}
\]

Every block outside C is cheap at rate lambda per visit, including
E blocks with terminal level six. This distinction is preserved below.

## 2. Disjoint internal drops and the old fixed weights

### Lemma 1. Total downward variation

Let

\[
\mathcal V=U_q-S_p-d.
\]

The sum of all downward slack changes from p through q is at most V.
In particular the sum of the positive internal net drops of any
collection of disjoint blocks is at most V. Moreover

\[
\boxed{\mathcal V<\frac{249}{340}m-\frac{122}{5}.}
\tag{6}
\]

**Proof.** Barrier increments belong to {1,2} and valuations are
positive. Hence

\[
\sum_{i=p+1}^q(a_i-w_i)_+
\le\sum_{i=p+1}^q(a_i-1)
=S_q-S_p-d\le U_q-S_p-d.
\]

An internal net drop is no larger than the downward variation over
its internal transitions, and different blocks have disjoint internal
transitions. Also `kappa<8/5` gives
`V<3(L+d)/5-146/5`. Since `d<=3m/4` and
`L<=8(m+17)/17`, substitution gives (6). No guard at q+1 is used.
QED.

### Theorem 2. Improved fixed-weight deep-entry bound

For every integer D>=5,

\[
\boxed{\mathcal W_{>D}\le\frac{79648}{D}\mathcal V
\le\frac{100304}{D+1}\mathcal V.}
\tag{7}
\]

**Proof.** A charged deep block cannot have ell=0, since then its
terminal equals its anchor and has sigma>=D+1>5. Thus ell>=1 and
sigma=h+u>=1. Its internal net slack drop is
`x-sigma>=D+1-sigma>0`. For sigma=1,...,5,

\[
\frac{w_\sigma}{D+1-\sigma}\le\frac{w_1}{D}.
\tag{8}
\]

After cross multiplication the difference is
`D*(w_1-w_sigma)-w_1*(sigma-1)`. At D=5 the five values are
`0,28352,15984,56036,15543`; they are nondecreasing in D.
Therefore each deep weight is at most `(w_1/D)` times the internal
net drop. Sum using Lemma 1. Finally
`w_1*(D+1)<=w_0*D` for D>=5 gives the second bound. QED.

Consequently the sufficient weighted m/60 condition may be reduced to

\[
\mathcal W_{\le D}+\frac{79648}{D}\mathcal V
\le2652m-3376.
\tag{9}
\]

The floor-sensitive right side is `5184m-3376(d+1)`. These are
sufficient source conditions, not estimates proved for the source.

### Corollary 2.1. A growing cutoff removes the deep weight to o(m)

For every nonbase prescribed parameter,

\[
\boxed{\mathcal W_{>r}<2^{-38}m.}
\tag{10}
\]

The additional count `29 B_(<=r)<=m` would contradict the retained
strict-loss condition. The conservative threshold remains m>=356538.

**Proof.** Nonbase parameters have r>=4+2^54>2^54. Equations (6)--(7)
give

\[
\mathcal W_{>r}<\frac{4958088}{85r}m<2^{-38}m,
\]

because `4958088<85*2^16`. The O(m/r) bound is o(m).
Use `W_(<=r)<=100304 B_(<=r)` in (5). Relative to the published
m/29 upper envelope the extra term is at most `m/(311040*2^38)`.
Subtracting the resulting upper envelope from the strict-loss lower
bound leaves

\[
\left(\frac{3353}{176175000}-\frac1{311040\,2^{38}}\right)m
-\frac{329784481}{48600000}.
\tag{11}
\]

Its slope is positive, and at m=356538 its value is
`25363/1409400000 - 356538/(311040*2^38)>0`. Every nonbase
parameter exceeds this threshold: the finite comparison at r=12
already gives m=2258610. The base r=4 uses its separate descent;
the proof does not apply Theorem 2 with D=4. QED.

## 3. Retaining the exact entry term gives a better carry price

The preserved original block budget states

\[
A_B\le Q_B=f_a\left[\frac{2^{-x}}3+A_\ell2^{-u}\right],
\quad A_\ell=\frac{2^{1-\ell}}3(1-(2/3)^\ell).
\tag{12}
\]

For ell>=1 this equals
`1/(3Gamma_a)+psi_(ell-1)/Gamma_c`, where
`psi_h=(3/2)^h-2/3`. To see (12) directly, the positive internal
valuations imply `S_(a+j)-S_a<=x-u-ell+j` for 1<=j<=ell.
Insert this in the original carry sum and sum the resulting geometric
series. The first carry term stays at its actual entry coefficient.

### Lemma 3. Exact deep-entry excess per unit of drop

For D>=7 and any charged block with x>=D+1,

\[
\boxed{A_B\le\lambda(\ell+1)+\rho_D(x-\sigma),\qquad
\rho_D=\frac{c_1+\varepsilon_D}{D},}
\tag{13}
\]
\[
c_1=\frac{869}{9720}=\frac19-2\lambda,
\qquad\varepsilon_D=\frac1{3\,2^{D+1}}.
\]

**Proof.** As above ell>=1. The possible phase branches are
`(ell,h)=(1,1),(1,2),(2,3),(2,4),(3,4),(3,5)`.
Since `h=floor(theta_a+ell*kappa)`,

\[
f_a\le F_{\ell,h}:=\min(1,3^\ell/2^h).
\]

Because x>=D+1, the positive excess divided by the internal net drop
is at most

\[
\frac{[F_{\ell,h}(\varepsilon_D+A_\ell2^{-u})
-\lambda(\ell+1)]_+}{D+1-h-u}.
\tag{14}
\]

Its denominator is positive: h+u=sigma<=5 and D>=7. For each
phase branch this ratio is maximized at u=0. Write its untruncated
version as `(a+b*2^(-u))/(C-u)`, where
`a=F*epsilon_D-lambda*(ell+1)<0`, `b=F*A_ell>0`, and
`C=D+1-h`. The value at u minus the value at u+1 equals

\[
\frac{-a+((C-u)/2-1)b2^{-u}}{(C-u)(C-u-1)}>0
\]

whenever the next undershoot is allowed. All allowed denominators are
at least three. Taking positive parts preserves this ordering.

It remains to compare six values at u=0. Put
`c_(ell,h)=F_(ell,h)*A_ell-lambda*(ell+1)`. The last column is the
numerator over 311040 of
`7*(c_1-c_(ell,h))-(h-1)*(c_1+1/768)`.

| ell | h | F | c_(ell,h) | Numerator |
|---:|---:|---|---|---:|
| 1 | 1 | 1 | 869/9720 | 0 |
| 1 | 2 | 3/4 | 599/9720 | 32267 |
| 2 | 3 | 1 | 389/6480 | 7526 |
| 2 | 4 | 9/16 | 253/12960 | 67513 |
| 3 | 4 | 1 | 37/2430 | 76865 |
| 3 | 5 | 27/32 | 943/155520 | 68602 |

Here `c_(ell,h)<=c_1` and `epsilon_D<=1/768`. Therefore

\[
\begin{split}
&(\varepsilon_D+c_1)(D+1-h)
-D(F_{\ell,h}\varepsilon_D+c_{\ell,h})\\
&\quad\ge D(c_1-c_{\ell,h})-(h-1)(c_1+\varepsilon_D)\\
&\quad\ge7(c_1-c_{\ell,h})-(h-1)(c_1+1/768)\ge0.
\end{split}
\]

This bounds every ratio in (14) by rho_D. Replacing the incoming term
by epsilon_D and the denominator by D+1-sigma enlarged that ratio,
so the result holds for its actual x and cost. Multiply by x-sigma.
The maximizing phase envelope is ell=1,u=0,h=1; no attainment by the
prescribed source is asserted. QED.

The cutoff D>=7 is part of this formula's proved range. Formal controls
at D=5 and D=6 disprove extending the same rho_D formula downward.

### Theorem 4. Carry ledger with a bounded-anchor remainder

For every D>=7,

\[
\boxed{\Delta e\le\lambda(d+1)
 +\frac{\mathcal W_{\le D}}{311040}
 +\rho_D\mathcal V-\frac1{3\Gamma_p}.}
\tag{15}
\]

**Proof.** Blocks outside C cost at most lambda per visit. Charged
blocks with x<=D use their old terminal weights; charged blocks with
x>=D+1 use Lemma 3. Their positive internal net drops sum to at most
V by Lemma 1. The visit lengths sum to d+1. The block costs telescope
to `e_(q+1)-e_p`; subtract `1/(3Gamma_p)` to obtain Delta e. QED.

This estimates **actual carry excess** more accurately. It does not
assert the generally false strengthening
`W_(>D)<=311040*rho_D*V` for the old fixed weights. The fresh checker
includes a formal negative control for that mistaken substitution.

## 4. A fixed-depth sufficient source target

At D=7,

\[
\rho_7=\frac{28213}{2177280}.
\]

### Corollary 4.1. A weighted source budget at anchor depth seven

No retained actual feasible strict-loss failure with m>=2048785 can
satisfy

\[
\boxed{\mathcal W_{\le7}\le512m.}
\tag{16}
\]

The additional count

\[
\boxed{196 B_{\le7}\le m}
\tag{17}
\]

would suffice. Every nonbase prescribed parameter meets the size
threshold. These are direct contradiction targets; they need not
establish the stronger estimate Delta e<=m/60.

**Proof.** The retained feasible strict-loss condition requires

\[
\Delta e>\frac{34703m-12194703}{1800000}.
\]

Combine (6), (15), and (16), use `d<=3m/4`, and discard the negative
initial-visit term. The lower envelope minus this upper envelope is

\[
\frac{292199}{92534400000}m-\frac{489095401}{75600000}.
\tag{18}
\]

It is positive when
`m>598652770824/292199`, hence for every integer m>=2048785.
At that first integer its value is `157391/92534400000>0`.
The comparison at r=12 gives m=2258610; every nonbase parameter is
larger. Finally
`100304/196=25076/49=512-12/49<512`, so (17) implies (16).
All other actual feasibility and endpoint hypotheses remain required.
QED.

## 5. Exactly which local words are bounded

### Proposition 5. Internal vocabulary and the following guard

For a charged block whose anchor satisfies x<=D, its internal valuation
word has ell<=3 and total `S_c-S_a=x-u<=D`. The number of such positive
words is at most

\[
\boxed{\sum_{\ell=0}^3\binom D\ell=\frac{D^3+5D+6}{6}.}
\tag{19}
\]

If the next anchor b is also guarded, in particular when b<=q, then
the crossing valuation satisfies `1<=a_b<=7`. Thus the complete block
words lie in a vocabulary at most seven times as large. At D=7 these
upper bounds are respectively **64** and **448**.

**Proof.** The internal-total identity follows from (3). Positive
length-ell words with total at most D correspond to ell-element subsets
of {1,...,D}, their cumulative partial sums. Include the empty word and
sum. Under the additional guard,
`a_b=S_b-S_c<=U_b-S_c=sigma+(U_b-U_c)<=5+2=7`.
Append one of at most seven values. QED.

These are upper counts that may include words incompatible with other
conditions. For the last block ending at q+1, no bound on its crossing
valuation follows without that extra guard. Its internal word and the
carry ledger still have their stated bounds. A finite local vocabulary
does not bound the number of blocks, long factors, or source residues.

## 6. Bounded anchor depth still requires moving source precision

This section generalizes the published delta<=3 inverse-precision lemma
in [SOURCE_PRECISION_AND_LONG_WINDOWS.md](../../source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md),
Corollary 1.1. The exact source isometry, zero high inverse-bit
interpretation, and fixed-cylinder limitation are inherited from that
source. They are not new conceptual bridges discovered in this recovery.

### Proposition 6. Precision at a bounded anchor

At an actual anchor a>=17 with delta_a<=D, the complete prefix has
parameter precision K=S_a-51 satisfying

\[
\boxed{K\ge\frac{L-2D-59}{2}.}
\tag{20}
\]

If D=7 or D=r, the first anchor p is excluded automatically. In these
two cases respectively,

\[
K\ge3^r-36,\qquad K\ge3^r-r-29.
\tag{21}
\]

The least nonnegative inverse parameter residue J_a modulo 2^K equals
the ordinary integer j. Every inverse bit in positions bit_length(j)
through K-1 is consequently zero, with bit_length(0)=0.

**Proof.** Because L is odd and a>=17,

\[
\lfloor(L+a+2)\kappa\rfloor
\ge\lfloor(L+19)\kappa\rfloor\ge\frac{3(L+19)}2.
\]

Hence `U_a>=(L+43)/2`, and `S_a>=U_a-D` yields (20).
At p the preserved comparison is
`delta_p>L/2-32=3^r-63/2`, exceeding both 7 and r for every r>=4.
Check r=4 and note the positive successive differences. Thus every
specified bounded anchor has a>=17. Substituting L gives (21);
both lower bounds are at least r for r>=4, again by their values at
four and positive successive differences.

The inherited complete-word source isometry gives one class
`J_a mod2^(S_a-51)`, retaining terminal oddness. Since
`0<=j<r<2^K`, and j realizes the prefix, its canonical residue is
the ordinary integer j. This proves the zero-bit statement. QED.

### Inherited fixed-cylinder limitation, with its exact quantifiers

Fix a finite complete word W extending P, of total S and depth K=S-51,
and a fixed congruence `j=j_0 mod2^b`. Let J_W be the word's inverse
class. They are compatible exactly when
`J_W=j_0 mod2^min(K,b)`. If compatible, their intersection is one
class modulo `2^max(K,b)` and contains arbitrarily large ordinary j.
For all sufficiently large such j, W is actual and all original-target
guards along that fixed prefix hold. This is the published Proposition 1
and its following guard observation, with an elementary intersection
of power-of-two classes.

Indeed, for any fixed prefix index i and its affine numerator B_i,

\[
\frac{y_i(j)}{N_j}
>\frac{3^{i+2}}{2^{S_i+7}}\left(\frac32\right)^{L_j}
\longrightarrow\infty.
\]

There are finitely many such indices; intervening shortcut states are
above the smaller adjacent odd checkpoint. But their slack also tends
to infinity. These arbitrarily large realizations become **deep**;
they do not realize a fixed shallow-entry event at the moving height.

Thus a fixed compatible forbidden-word list or fixed-period frequency
does not by itself exclude every guarded prescribed source. This is
not an impossibility theorem for all finite algorithms: a method using
the complete ordinary j, its end marker, the moving L/horizon, exact
high inverse bits, or endpoint arithmetic lies outside that fixed-data
claim. The missing theorem must connect the costly shallow-entry count
to such moving source information. No nonzero high inverse bit is
forced here.

## 7. Fresh verification and remaining work

The accompanying [verifier](verify_bounded_entry.py) and
[receipt](validation.json) distinguish fixed terminal weights from exact
carry excess, test all six phase branches and their undershoot monotonicity,
exercise positive formal blocks and guarded relative profiles, and retain
the original initial-visit subtraction. D=5 and D=6 are negative controls
for the proposed rho formula; another negative control shows why the last
unguarded crossing cannot be given the seven-value bound.

Only the r=4 source is materialized, on its 200 guarded cuts 16 through
215. These are not its full declared q. Finite comparisons for other r
are arithmetic bounds, not source trajectories; no enormous nonbase
source or moving-precision word is evaluated. The ordinary proofs and
fresh finite controls do not establish the remaining source budget.
No historical suite, new Lean replay, external peer review, or new deep
external input is claimed.
